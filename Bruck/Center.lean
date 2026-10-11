module

public import Bruck.Endomorphism

@[expose] public section

set_option linter.unusedSimpArgs false
namespace Bruck.Loop
universe u
variable {Q : Type u} [Loop Q]

/-- The usual loop center: commutant and all three nuclei. -/
structure Central (c : Q) : Prop where
  commutes : ∀ x, c*x=x*c
  left : ∀ x y, (c*x)*y=c*(x*y)
  middle : ∀ x y, (x*c)*y=x*(c*y)
  right : ∀ x y, (x*y)*c=x*(y*c)

/-- In a left Bol loop, the commutant intersected with the left nucleus is the full center. -/
theorem central_of_commutant_left {c : Q} (hc : InCommutant c)
    (hl : ∀ x y, (c*x)*y=c*(x*y)) : Central c := by
  have h := Bruck.bol_nuclei_of_commutant_left (fun h => left_cancel h) bol hc hl
  exact ⟨hc, hl, h.1, h.2⟩

theorem central_of_translation_commute {c : Q}
    (h : ∀ y, Perm.Commute (L c) (L y) ∧ Perm.Commute (L c) (R y)) : Central c :=
  central_of_commutant_left (fun y => by
    simpa only [Perm.mul_apply, L_apply, mul_one] using
      congrArg (fun p : Perm Q => p 1) (h y).1)
    (fun x y => (congrArg (fun p : Perm Q => p x) (h y).2).symm)

namespace Central
 theorem translation_commute {c : Q} (hc : Central c) (y : Q) :
     Perm.Commute (L c) (L y) ∧ Perm.Commute (L c) (R y) := by
  constructor
  · apply Perm.ext; intro z
    change c*(y*z)=y*(c*z)
    rw [← hc.left, hc.commutes y, hc.middle]
  · exact Perm.ext fun z => (hc.left z y).symm
 theorem one : Central (1 : Q) :=
  central_of_commutant_left
    (fun x => (one_mul x).trans (mul_one x).symm)
    (fun x y => (congrArg (fun t => t*y) (one_mul x)).trans (one_mul (x*y)).symm)
 theorem L_mul {c : Q} (hc : Central c) (x : Q) : L (c*x)=L c*L x :=
    Perm.ext fun y => hc.left x y
 theorem mul {c d : Q} (hc : Central c) (hd : Central d) : Central (c*d) :=
  central_of_commutant_left
    (fun x => (hc.left d x).trans
      ((congrArg (fun t => c*t) (hd.commutes x)).trans
        ((hc.left x d).symm.trans
          ((congrArg (fun t => t*d) (hc.commutes x)).trans (hc.middle x d)))))
    (fun x y => (congrArg (fun t => t*y) (hc.left d x)).trans
      ((hc.left (d*x) y).trans
        ((congrArg (fun t => c*t) (hd.left x y)).trans (hc.left d (x*y)).symm)))
 theorem inv {c : Q} (hc : Central c) : Central c⁻¹ := by
  apply central_of_commutant_left
  · intro x
    apply left_cancel (x := c)
    have hx : c*(x*c⁻¹)=x := (hc.left x c⁻¹).symm.trans
      ((congrArg (fun t => t*c⁻¹) (hc.commutes x)).trans
        ((hc.middle x c⁻¹).trans
          ((congrArg (fun t => x*t) (mul_inv c)).trans (mul_one x))))
    exact (lip' c x).trans hx.symm
  · intro x y
    apply left_cancel (x := c)
    exact (hc.left (c⁻¹*x) y).symm.trans
      ((congrArg (fun t => t*y) (lip' c x)).trans (lip' c (x*y)).symm)
end Central

theorem generator_disp_central_of_central {u v : Q}
    (hc : CentralInner (lam u v)) (x : Q) : Central (disp (lam u v) x) :=
  central_of_commutant_left (displacement_commutant_of_central hc (lam_innerAuto u v) x) fun y z =>
    ((cocycle_rigidity (disp_mul_of_central hc (lam_innerAuto u v))
      (displacement_commutant_of_central hc (lam_innerAuto u v))
      (disp_right_cocycle_of_central hc (lam_innerAuto u v)) x z
      (displacement_square_zero_of_central hc z)).2 y).symm

theorem generator_disp_central (haim : AIM (Q := Q)) (u v x : Q) :
    Central (disp (lam u v) x) :=
  generator_disp_central_of_central (haim.centralInner (lam_inner u v)) x

/-- Equality modulo the actual center, not a one-sided nucleus. -/
def CenterRel (x y : Q) : Prop := ∃ c, Central c ∧ y=c*x
 theorem centerRel_refl (x : Q) : CenterRel x x := ⟨1, .one, (one_mul x).symm⟩
 theorem centerRel_symm {x y : Q} (h : CenterRel x y) : CenterRel y x := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c⁻¹, hc.inv, (lip c x).symm⟩
 theorem centerRel_trans {x y z : Q} (hxy : CenterRel x y) (hyz : CenterRel y z) : CenterRel x z := by
  obtain ⟨c, hc, rfl⟩ := hxy
  obtain ⟨d, hd, rfl⟩ := hyz
  exact ⟨d*c, hd.mul hc, (hd.left c x).symm⟩

def centerSetoid (Q : Type u) [Loop Q] : Setoid Q :=
  ⟨CenterRel, ⟨centerRel_refl, @centerRel_symm _ _, @centerRel_trans _ _⟩⟩

def CenterQuotient (Q : Type u) [Loop Q] := Quotient (centerSetoid Q)
def project (x : Q) : CenterQuotient Q := Quotient.mk (centerSetoid Q) x

theorem centerRel_mul {x x' y y' : Q} (hx : CenterRel x x') (hy : CenterRel y y') :
    CenterRel (x*y) (x'*y') := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  refine ⟨c*d, hc.mul hd, ?_⟩
  calc
    (c*x)*(d*y) = c*(x*(d*y)) := hc.left _ _
    _ = c*(d*(x*y)) := congrArg (fun t => c*t)
      ((hd.middle x y).symm.trans
        ((congrArg (fun t => t*y) (hd.commutes x).symm).trans (hd.left x y)))
    _ = (c*d)*(x*y) := (hc.left _ _).symm
 theorem centerRel_inv {x y : Q} (h : CenterRel x y) : CenterRel x⁻¹ y⁻¹ := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c⁻¹, hc.inv, aip c x⟩

instance : One (CenterQuotient Q) := ⟨project 1⟩
instance : Mul (CenterQuotient Q) := ⟨fun p q =>
  Quotient.liftOn₂ p q (fun x y => project (x*y))
    (fun _ _ _ _ hx hy => Quotient.sound (centerRel_mul hx hy))⟩
instance : Inv (CenterQuotient Q) := ⟨fun p =>
  Quotient.liftOn p (fun x => project x⁻¹) (fun _ _ h => Quotient.sound (centerRel_inv h))⟩

@[simp] theorem project_one : project (1 : Q) = 1 := rfl
@[simp] theorem project_mul (x y : Q) : project (x*y)=project x*project y := rfl
@[simp] theorem project_inv (x : Q) : project x⁻¹=(project x)⁻¹ := rfl

theorem project_surjective (a : CenterQuotient Q) : ∃ x, project x=a :=
  Quotient.inductionOn a (fun x => ⟨x, rfl⟩)
 theorem project_eq_one_iff (x : Q) : project x=1 ↔ Central x := by
  constructor
  · intro h
    have hr : CenterRel 1 x := centerRel_symm (Quotient.exact h)
    obtain ⟨c, hc, he⟩ := hr
    rw [mul_one] at he
    rw [he]
    exact hc
  · intro hc
    exact (Quotient.sound (show CenterRel (1 : Q) x from ⟨x, hc, (mul_one x).symm⟩)).symm

namespace CenterQuotient
@[simp] theorem one_mul (a : CenterQuotient Q) : 1*a=a :=
  Quotient.inductionOn a (fun x => congrArg project (Loop.one_mul x))
@[simp] theorem mul_one (a : CenterQuotient Q) : a*1=a :=
  Quotient.inductionOn a (fun x => congrArg project (Loop.mul_one x))
@[simp] theorem mul_inv (a : CenterQuotient Q) : a*a⁻¹=1 :=
  Quotient.inductionOn a (fun x => congrArg project (Loop.mul_inv x))
@[simp] theorem inv_mul (a : CenterQuotient Q) : a⁻¹*a=1 :=
  Quotient.inductionOn a (fun x => congrArg project (Loop.inv_mul x))
end CenterQuotient

end Bruck.Loop
