module

public import Std

@[expose] public section

/-! Small, explicit permutation foundation. Composition is right to left. -/
set_option linter.unusedSimpArgs false

namespace Bruck
universe u

structure Perm (Q : Type u) where
  toFun : Q → Q
  invFun : Q → Q
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

namespace Perm
variable {Q : Type u}
instance : CoeFun (Perm Q) (fun _ => Q → Q) := ⟨toFun⟩
@[ext] theorem ext {p q : Perm Q} (h : ∀ x, p x = q x) : p = q := by
  have hf : p.toFun = q.toFun := funext h
  have hi : p.invFun = q.invFun := by
    funext x
    exact (congrArg p.invFun (q.right_inv x)).symm.trans
      ((congrArg p.invFun (h (q.invFun x))).symm.trans (p.left_inv _))
  cases p; cases q; cases hf; cases hi; rfl

instance : One (Perm Q) := ⟨⟨id, id, fun _ => rfl, fun _ => rfl⟩⟩
instance : Mul (Perm Q) := ⟨fun p q => ⟨fun x => p (q x), fun x => q.invFun (p.invFun x),
  fun x => by simp only [p.left_inv, q.left_inv],
  fun x => by simp only [q.right_inv, p.right_inv]⟩⟩
instance : Inv (Perm Q) := ⟨fun p => ⟨p.invFun, p.toFun, p.right_inv, p.left_inv⟩⟩
@[simp] theorem one_apply (x : Q) : (1 : Perm Q) x = x := rfl
@[simp] theorem mul_apply (p q : Perm Q) (x : Q) : (p * q) x = p (q x) := rfl
@[simp] theorem mul_one (p : Perm Q) : p * 1 = p := rfl
@[simp] theorem one_mul (p : Perm Q) : 1 * p = p := rfl
@[simp] theorem mul_inv (p : Perm Q) : p * p⁻¹ = 1 := ext p.right_inv
@[simp] theorem inv_mul (p : Perm Q) : p⁻¹ * p = 1 := ext p.left_inv
@[simp] theorem inv_inv (p : Perm Q) : (p⁻¹)⁻¹ = p := rfl
theorem assoc (p q r : Perm Q) : (p * q) * r = p * (q * r) := rfl
@[simp] theorem mul_inv_cancel_left (p q : Perm Q) : p * (p⁻¹ * q) = q := ext fun x => p.right_inv (q x)

def Commute (p q : Perm Q) : Prop := p * q = q * p
namespace Commute
 theorem symm {p q : Perm Q} (h : Commute p q) : Commute q p := Eq.symm h
 theorem inv_right {p q : Perm Q} (h : Commute p q) : Commute p q⁻¹ := by
  apply ext; intro x
  change p (q.invFun x) = q.invFun (p x)
  have he := congrArg (fun s : Perm Q => q.invFun (s (q.invFun x))) h
  change q.invFun (p (q (q.invFun x))) = q.invFun (q (p (q.invFun x))) at he
  simpa only [q.left_inv, q.right_inv] using he.symm
 theorem inv_left {p q : Perm Q} (h : Commute p q) : Commute p⁻¹ q := (h.symm.inv_right).symm
 theorem mul_right {p q r : Perm Q} (hq : Commute p q) (hr : Commute p r) : Commute p (q*r) :=
  (congrArg (fun s => s*r) hq).trans (congrArg (fun s => q*s) hr)
 theorem mul_left {p q r : Perm Q} (hp : Commute p r) (hq : Commute q r) : Commute (p*q) r := (hp.symm.mul_right hq.symm).symm
end Commute

def conj (p q : Perm Q) := p*q*p⁻¹
@[simp] theorem conj_mul (p q r : Perm Q) : conj p (q*r) = conj p q * conj p r :=
  ext fun x => (congrArg (fun z => p (q z)) (p.left_inv (r (p.invFun x)))).symm
@[simp] theorem conj_inv (p q : Perm Q) : conj p q⁻¹ = (conj p q)⁻¹ := rfl
theorem conj_eq {p q : Perm Q} (h : Commute p q) : conj p q = q :=
  ext fun x => (congrArg (fun s : Perm Q => s (p.invFun x)) h).trans
    (congrArg q (p.right_inv x))
/-- Conjugation differences satisfy a cocycle across a fixed factor. -/
theorem factor_cocycle {alpha p q r k : Perm Q}
    (hf : p*q=r*k) (hk : Commute alpha k) :
    conj alpha r*r⁻¹=(conj alpha p*p⁻¹)*p*(conj alpha q*q⁻¹)*p⁻¹ := by
  have h := (congrArg (fun s : Perm Q => alpha*s*alpha⁻¹*s⁻¹) hf).trans
    (congrArg (fun s : Perm Q => alpha*r*s*r⁻¹) (conj_eq hk.inv_left.symm))
  refine h.symm.trans (ext fun x => ?_)
  let t := alpha.invFun (q.invFun (p.invFun x))
  exact ((congrArg (fun z => alpha (p (alpha.invFun z)))
    (p.left_inv (alpha (q t)))).trans
      (congrArg (fun z => alpha (p z)) (alpha.left_inv (q t)))).symm


end Perm
end Bruck
