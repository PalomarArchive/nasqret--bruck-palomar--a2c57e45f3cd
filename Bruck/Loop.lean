module

public import Bruck.Perm

@[expose] public section

namespace Bruck
universe u

/-- Ordinary left Bruck loop axioms, with a chosen two-sided inverse and
right division. No associativity, torsion, or inner-map axioms are included. -/
class Loop (Q : Type u) extends Mul Q, One Q, Inv Q where
  rd : Q → Q → Q
  one_mul : ∀ x : Q, 1 * x = x
  mul_one : ∀ x : Q, x * 1 = x
  mul_inv : ∀ x : Q, x * x⁻¹ = 1
  inv_mul : ∀ x : Q, x⁻¹ * x = 1
  left_cancel : ∀ {x y z : Q}, x*y = x*z → y=z
  right_cancel : ∀ {x y z : Q}, y*x = z*x → y=z
  rd_mul : ∀ x y : Q, rd (x*y) y = x
  mul_rd : ∀ x y : Q, rd x y * y = x
  bol : ∀ x y z : Q, x * (y * (x*z)) = (x*(y*x))*z
  aip : ∀ x y : Q, (x*y)⁻¹ = x⁻¹*y⁻¹

namespace Loop
variable {Q : Type u} [Loop Q]
attribute [simp] one_mul mul_one mul_inv inv_mul rd_mul mul_rd
@[simp] theorem rd_self (x : Q) : rd x x = 1 := by
  have := rd_mul (1 : Q) x
  simpa only [one_mul] using this
@[simp] theorem inv_inv (x : Q) : (x⁻¹)⁻¹ = x :=
  left_cancel ((mul_inv x⁻¹).trans (inv_mul x).symm)
@[simp] theorem lip (x z : Q) : x⁻¹ * (x*z) = z := by
  apply left_cancel (x := x)
  rw [bol, inv_mul, mul_one]
@[simp] theorem lip' (x z : Q) : x * (x⁻¹*z) = z := by
  simpa only [inv_inv] using lip x⁻¹ z
 theorem left_alt (x z : Q) : (x*x)*z = x*(x*z) := by
  simpa only [one_mul] using (bol x 1 z).symm

def L (x : Q) : Perm Q := ⟨fun y => x*y, fun y => x⁻¹*y, lip x, lip' x⟩
def R (x : Q) : Perm Q := ⟨fun y => y*x, fun y => rd y x, fun y => rd_mul y x, fun y => mul_rd y x⟩
@[simp] theorem L_apply (x y : Q) : L x y = x*y := rfl
@[simp] theorem R_apply (x y : Q) : R x y = y*x := rfl
@[simp] theorem Linv_apply (x y : Q) : (L x)⁻¹ y = x⁻¹*y := rfl
@[simp] theorem Rinv_apply (x y : Q) : (R x)⁻¹ y = rd y x := rfl
@[simp] theorem L_inv (x : Q) : L x⁻¹ = (L x)⁻¹ := by
  apply Perm.ext; intro y; rfl
@[simp] theorem L_one : L (1 : Q) = 1 := Perm.ext fun y => one_mul y
 theorem L_bol (x y : Q) : L x * L y * L x = L (x*(y*x)) :=
  Perm.ext fun z => bol x y z
 theorem L_square (x : Q) : L (x*x) = L x * L x := Perm.ext fun z => left_alt x z

def lam (x y : Q) : Perm Q := (L (x*y))⁻¹ * L x * L y
@[simp] theorem lam_apply (x y z : Q) : lam x y z = (x*y)⁻¹*(x*(y*z)) := rfl
@[simp] theorem lam_one (x y : Q) : lam x y 1 = 1 := by simp

/-- Generated multiplication groups, represented without a subgroup library. -/
inductive InMlt : Perm Q → Prop
  | one : InMlt 1
  | left (x : Q) : InMlt (L x)
  | right (x : Q) : InMlt (R x)
  | mul {p q} : InMlt p → InMlt q → InMlt (p*q)
  | inv {p} : InMlt p → InMlt p⁻¹

def Inner (p : Perm Q) : Prop := InMlt p ∧ p 1 = 1
def AIM : Prop := ∀ p q : Perm Q, Inner p → Inner q → Perm.Commute p q
 theorem lam_inner (x y : Q) : Inner (lam x y) :=
  ⟨.mul (.mul (.inv (.left _)) (.left _)) (.left _), lam_one x y⟩

/-- Membership in the center of the full inner mapping group. -/
def CentralInner (p : Perm Q) : Prop :=
  Inner p ∧ ∀ q : Perm Q, Inner q → Perm.Commute p q

/-- The argument needs centrality of each defining left inner map. -/
def CentralLeftInner : Prop := ∀ u v : Q, CentralInner (lam u v)

theorem AIM.centralInner (haim : AIM (Q := Q)) {p : Perm Q} (hp : Inner p) :
    CentralInner p := ⟨hp, fun q hq => haim p q hp hq⟩

theorem AIM.centralLeftInner (haim : AIM (Q := Q)) : CentralLeftInner (Q := Q) :=
  fun u v => haim.centralInner (lam_inner u v)

/-- A multiplicative function. Identity and inverse preservation follow by cancellation. -/
def Endo (f : Q → Q) : Prop := ∀ x y, f (x*y)=f x*f y
namespace Endo
 theorem map_mul {f : Q → Q} (hf : Endo f) (x y : Q) : f (x*y)=f x*f y := hf x y
 theorem map_one {f : Q → Q} (hf : Endo f) : f 1=1 :=
  right_cancel ((hf 1 1).symm.trans
    ((congrArg f (one_mul (1 : Q))).trans (one_mul (f 1)).symm))
 theorem map_inv {f : Q → Q} (hf : Endo f) (x : Q) : f x⁻¹=(f x)⁻¹ :=
  left_cancel ((hf x x⁻¹).symm.trans
    ((congrArg f (mul_inv x)).trans (hf.map_one.trans (mul_inv (f x)).symm)))
end Endo

/-- Homomorphisms intertwine the defining left inner maps. -/
theorem Endo.map_lam {f : Q → Q} (hf : Endo f) (u v z : Q) :
    f (lam u v z)=lam (f u) (f v) (f z) := by
  have hi := (hf.map_inv (u*v)).trans (congrArg Inv.inv (hf u v))
  have hm := (hf u (v*z)).trans (congrArg (fun t => f u*t) (hf v z))
  exact (hf (u*v)⁻¹ (u*(v*z))).trans
    ((congrArg (fun t => t*f (u*(v*z))) hi).trans
      (congrArg (fun t => (f u*f v)⁻¹*t) hm))

/-- An automorphism is a multiplicative permutation. -/
def Auto (p : Perm Q) : Prop := Endo p
namespace Auto
 theorem map_inv {p : Perm Q} (hp : Auto p) (x : Q) : p x⁻¹=(p x)⁻¹ := Endo.map_inv hp x

end Auto

end Loop
end Bruck
