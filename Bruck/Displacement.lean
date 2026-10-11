module

public import Bruck.Structure
public import Bruck.Generic

@[expose] public section

set_option linter.unusedSimpArgs false
namespace Bruck
universe u
/-- Optional alternative auxiliary. The common-factor criterion needs only
the displayed left Bol inverse laws; the main proof uses the cocycle route. -/
theorem bol_common_factor_commutes {Q : Type u} [Mul Q] [One Q] [Inv Q]
    (mul_one : ∀ t : Q, t*1=t) (inv_mul : ∀ t : Q, t⁻¹*t=1)
    (lip : ∀ s t : Q, s⁻¹*(s*t)=t) (lip' : ∀ s t : Q, s*(s⁻¹*t)=t)
    (bol : ∀ r s t : Q, r*(s*(r*t))=(r*(s*r))*t)
    (left_alt : ∀ r t : Q, (r*r)*t=r*(r*t))
    {a c x : Q} (hl : ∀ z, c*(x*z)=a*z) (hr : ∀ z, c*(z*x)=z*a) :
    ∀ y, c*y=y*c := by
  have left_cancel {r s t : Q} (h : r*s=r*t) : s=t :=
    (lip r s).symm.trans ((congrArg (fun z => r⁻¹*z) h).trans (lip r t))
  have hi : x⁻¹*a=c := by
    simpa only [inv_mul, mul_one] using (hr x⁻¹).symm
  have hx : x*c=a := (congrArg (fun t => x*t) hi.symm).trans (lip' x a)
  have hli (t : Q) : a*(x⁻¹*t)=c*t :=
    (hl (x⁻¹*t)).symm.trans (congrArg (fun z => c*z) (lip' x t))
  have hsquare : c*((x*x)*c)=a*a :=
    (congrArg (fun z => c*z) (left_alt x c)).trans
      ((hl (x*c)).trans (congrArg (fun z => a*z) hx))
  have hrev (t : Q) : x*(c*t)=a*t := by
    apply left_cancel (r := a)
    calc
      a*(x*(c*t)) = c*(x*(x*(c*t))) := (hl (x*(c*t))).symm
      _ = c*((x*x)*(c*t)) := congrArg (fun z => c*z) (left_alt x (c*t)).symm
      _ = (c*((x*x)*c))*t := bol c (x*x) t
      _ = (a*a)*t := congrArg (fun z => z*t) hsquare
      _ = a*(a*t) := left_alt a t
  intro y
  have hs : c*(x⁻¹*y)=x⁻¹*(y*c) := by
    calc
      c*(x⁻¹*y) = c*(x⁻¹*(y*(x⁻¹*x))) := by rw [inv_mul, mul_one]
      _ = c*((x⁻¹*(y*x⁻¹))*x) := congrArg (fun z => c*z) (bol x⁻¹ y x)
      _ = (x⁻¹*(y*x⁻¹))*a := hr _
      _ = x⁻¹*(y*(x⁻¹*a)) := (bol x⁻¹ y a).symm
      _ = x⁻¹*(y*c) := congrArg (fun z => x⁻¹*(y*z)) hi
  exact (hli y).symm.trans ((hrev (x⁻¹*y)).symm.trans
    ((congrArg (fun z => x*z) hs).trans (lip' x (y*c))))
end Bruck

namespace Bruck.Loop
universe u
variable {Q : Type u} [Loop Q]

/-- The displacement argument needs an automorphic inner map. -/
structure InnerAuto (p : Perm Q) : Prop where
  inner : Inner p
  auto : Auto p
theorem lam_innerAuto (u v : Q) : InnerAuto (lam u v) :=
  ⟨lam_inner u v, lam_auto u v⟩

def twist (x : Q) : Perm Q := (L x)⁻¹ * R x
def rightInner (u v : Q) : Perm Q := (R (u*v))⁻¹ * R v * R u
@[simp] theorem twist_apply (x z : Q) : twist x z = x⁻¹*(z*x) := rfl
@[simp] theorem rightInner_apply (u v z : Q) : rightInner u v z = rd ((z*u)*v) (u*v) := rfl
 theorem twist_inner (x : Q) : Inner (twist x) :=
  ⟨.mul (.inv (.left _)) (.right _), by simp⟩
 theorem rightInner_inner (u v : Q) : Inner (rightInner u v) :=
  ⟨.mul (.mul (.inv (.right _)) (.right _)) (.right _), by simp⟩
 theorem inner_fixed_transport_of_central {p q : Perm Q}
     (hp : CentralInner p) (hq : Inner q) {x : Q} (hx : q x=x) : q (p x)=p x := by
  have h := congrArg (fun z : Perm Q => z x) (hp.2 q hq)
  simpa only [Perm.mul_apply, hx] using h.symm

/-- Fixed-point transport for an element central in the full inner group. -/
theorem inner_displacement_L_of_central {h : Perm Q} (hh : CentralInner h) (x : Q) :
    L (h x*x⁻¹) = L (h x) * (L x)⁻¹ := by
  apply Perm.ext; intro y
  have hx : rightInner x⁻¹ y x = x := by
    change rd ((x*x⁻¹)*y) (x⁻¹*y) = x
    rw [mul_inv, one_mul]
    exact (congrArg (fun t => rd t (x⁻¹*y)) (lip' x y).symm).trans (rd_mul _ _)
  have hf := inner_fixed_transport_of_central hh (rightInner_inner x⁻¹ y) hx
  have hm := congrArg (fun z => z*(x⁻¹*y)) hf
  simpa only [rightInner_apply, mul_rd, Perm.mul_apply, L_apply, Linv_apply] using hm


def disp (alpha : Perm Q) (x : Q) := alpha x*x⁻¹
def D (alpha : Perm Q) (x : Q) := L (alpha x)*(L x)⁻¹

 theorem Auto.conj_L {p : Perm Q} (hp : Auto p) (x : Q) : Perm.conj p (L x) = L (p x) := by
  exact Perm.ext fun y => (hp x (p.invFun y)).trans
    (congrArg (fun z => p x*z) (p.right_inv y))
 theorem Auto.conj_R {p : Perm Q} (hp : Auto p) (x : Q) : Perm.conj p (R x) = R (p x) := by
  exact Perm.ext fun y => (hp (p.invFun y) x).trans
    (congrArg (fun z => z*p x) (p.right_inv y))
 theorem Auto.conj_twist {p : Perm Q} (hp : Auto p) (x : Q) : Perm.conj p (twist x) = twist (p x) := by
  simp only [twist, Perm.conj_mul, Perm.conj_inv, hp.conj_L, hp.conj_R]

theorem common_displacement_of_central {alpha : Perm Q}
    (hc : CentralInner alpha) (ha : InnerAuto alpha) (x : Q) :
    D alpha x = L (disp alpha x) ∧ D alpha x = R (alpha x)*(R x)⁻¹ := by
  have hl := inner_displacement_L_of_central hc x
  refine ⟨hl.symm, ?_⟩
  have ht : twist (alpha x) = twist x := by
    rw [← ha.auto.conj_twist]
    exact Perm.conj_eq (hc.2 _ (twist_inner x))
  have h := congrArg (fun z => L (alpha x)*z*(R x)⁻¹) ht
  simpa only [twist, Perm.assoc, Perm.mul_inv_cancel_left, Perm.mul_inv, Perm.mul_one, D] using h.symm

theorem recover_of_central {alpha : Perm Q}
    (hc : CentralInner alpha) (ha : InnerAuto alpha) (x : Q) :
    alpha x = disp alpha x*x := by
  have := congrArg (fun p : Perm Q => p x) (common_displacement_of_central hc ha x).1
  simpa only [D, Perm.mul_apply, L_apply, Linv_apply, inv_mul, mul_one] using this

def InCommutant (c : Q) : Prop := ∀ y, c*y=y*c

/-- The translation cocycle before any displacement commutativity is known. -/
def UnreversedCocycle (f : Q → Q) : Prop :=
  ∀ x y z, f (x*y)*(z*y)=f y*((f x*z)*y)

/-- Right-inner factorization supplies the unreversed cocycle directly. -/
theorem disp_unreversed_cocycle_of_central {alpha : Perm Q}
    (hc : CentralInner alpha) (ha : InnerAuto alpha) : UnreversedCocycle (disp alpha) := by
  intro x y z
  have fac : R y*R x=R (x*y)*rightInner x y := by
    simp only [rightInner, Perm.assoc, Perm.mul_inv_cancel_left]
  have h := Perm.factor_cocycle fac (hc.2 _ (rightInner_inner x y))
  let d (t : Q) := Perm.conj alpha (R t)*(R t)⁻¹
  have hd (t w : Q) : d t w=disp alpha t*w :=
    congrArg (fun p : Perm Q => p w)
      ((congrArg (fun p : Perm Q => p*(R t)⁻¹) (ha.auto.conj_R t)).trans
        ((common_displacement_of_central hc ha t).2.symm.trans (common_displacement_of_central hc ha t).1))
  have he := congrArg (fun p : Perm Q => p (z*y)) h
  change d (x*y) (z*y)=d y ((d x (rd (z*y) y))*y) at he
  have he' : d (x*y) (z*y)=d y ((d x z)*y) :=
    he.trans (congrArg (fun t => d y ((d x t)*y)) (rd_mul z y))
  exact (hd (x*y) (z*y)).symm.trans (he'.trans
    ((hd y ((d x z)*y)).trans
      (congrArg (fun t => disp alpha y*(t*y)) (hd x z))))

/-- The unreversed cocycle forces a multiplicative map into the commutant. -/
theorem unreversed_cocycle_calculus {f : Q → Q}
    (hr : UnreversedCocycle f) :
    (∀ x, InCommutant (f x)) ∧ Endo f :=
  (Bruck.cocycle_calculus one_mul mul_one mul_inv inv_mul
    (fun h => right_cancel h) lip aip hr).2

theorem displacement_commutant_of_central {alpha : Perm Q}
    (hc : CentralInner alpha) (ha : InnerAuto alpha) (x : Q) :
    InCommutant (disp alpha x) :=
  (unreversed_cocycle_calculus (disp_unreversed_cocycle_of_central hc ha)).1 x

/-- Compatibility interfaces for the original abelian-inner-group hypothesis. -/
theorem inner_fixed_transport (haim : AIM (Q := Q)) {p q : Perm Q}
    (hp : Inner p) (hq : Inner q) {x : Q} (hx : q x=x) : q (p x)=p x :=
  inner_fixed_transport_of_central (haim.centralInner hp) hq hx

theorem inner_displacement_L (haim : AIM (Q := Q)) {h : Perm Q} (hh : Inner h) (x : Q) :
    L (h x*x⁻¹) = L (h x) * (L x)⁻¹ :=
  inner_displacement_L_of_central (haim.centralInner hh) x

theorem common_displacement (haim : AIM (Q := Q)) {alpha : Perm Q}
    (ha : InnerAuto alpha) (x : Q) :
    D alpha x = L (disp alpha x) ∧ D alpha x = R (alpha x)*(R x)⁻¹ :=
  common_displacement_of_central (haim.centralInner ha.inner) ha x

theorem recover (haim : AIM (Q := Q)) {alpha : Perm Q} (ha : InnerAuto alpha) (x : Q) :
    alpha x = disp alpha x*x :=
  recover_of_central (haim.centralInner ha.inner) ha x

theorem disp_unreversed_cocycle (haim : AIM (Q := Q)) {alpha : Perm Q}
    (ha : InnerAuto alpha) : UnreversedCocycle (disp alpha) :=
  disp_unreversed_cocycle_of_central (haim.centralInner ha.inner) ha

theorem displacement_commutant (haim : AIM (Q := Q)) {alpha : Perm Q}
    (ha : InnerAuto alpha) (x : Q) : InCommutant (disp alpha x) :=
  displacement_commutant_of_central (haim.centralInner ha.inner) ha x

end Bruck.Loop
