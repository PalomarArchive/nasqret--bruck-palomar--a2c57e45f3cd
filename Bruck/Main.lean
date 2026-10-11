module

public import Bruck.Center

@[expose] public section

set_option linter.unusedSimpArgs false
namespace Bruck.Loop
universe u
variable {Q : Type u} [Loop Q]

theorem project_lam_of_central {x y : Q} (hc : CentralInner (lam x y)) (z : Q) : project (lam x y z)=project z := by
  have h : CenterRel z (lam x y z) :=
    ⟨disp (lam x y) z, generator_disp_central_of_central hc z,
      recover_of_central hc (lam_innerAuto x y) z⟩
  exact (Quotient.sound h).symm

namespace CenterQuotient
 theorem assoc_of_central_left_inner (hc : CentralLeftInner (Q := Q)) (a b c : CenterQuotient Q) : (a*b)*c=a*(b*c) := by
  induction a, b, c using Quotient.inductionOn₃ with
  | h x y z =>
    have h : (x*y)*lam x y z=x*(y*z) := lip' _ _
    have hh := congrArg project h
    simp only [project_mul, project_lam_of_central (hc x y)] at hh
    exact hh
 theorem commutative_of_central_left_inner (hc : CentralLeftInner (Q := Q)) (a b : CenterQuotient Q) : a*b=b*a :=
  Quotient.inductionOn₂ a b fun x y => by
    change project (x*y)=project (y*x)
    rw [← gyrocomm x y, project_lam_of_central (hc x y)]
end CenterQuotient

theorem project_lam (haim : AIM (Q := Q)) (x y z : Q) : project (lam x y z)=project z :=
  project_lam_of_central (haim.centralInner (lam_inner x y)) z

namespace CenterQuotient
 theorem assoc (haim : AIM (Q := Q)) (a b c : CenterQuotient Q) : (a*b)*c=a*(b*c) :=
  assoc_of_central_left_inner haim.centralLeftInner a b c
 theorem commutative (haim : AIM (Q := Q)) (a b : CenterQuotient Q) : a*b=b*a :=
  commutative_of_central_left_inner haim.centralLeftInner a b
end CenterQuotient

/-- Ordinary abelian-group laws, explicitly stated to avoid an external library. -/
structure AbelianGroupLaws (A : Type u) [Mul A] [One A] [Inv A] : Prop where
  assoc : ∀ x y z : A, (x*y)*z=x*(y*z)
  commutative : ∀ x y : A, x*y=y*x
  one_mul : ∀ x : A, 1*x=x
  mul_one : ∀ x : A, x*1=x
  inv_mul : ∀ x : A, x⁻¹*x=1
  mul_inv : ∀ x : A, x*x⁻¹=1

/-- A loop is centrally nilpotent of class at most two precisely when its
quotient by its full center is an abelian group. The quotient and its exact
kernel are constructed in `Center.lean`. -/
def NilpotencyClassAtMostTwo (Q : Type u) [Loop Q] : Prop :=
  AbelianGroupLaws (CenterQuotient Q)

/-- Centrality of every defining left inner map in the full inner group
suffices for an abelian quotient by the full loop center. -/
theorem bruck_central_left_inner_class_at_most_two (hc : CentralLeftInner (Q := Q)) :
    NilpotencyClassAtMostTwo Q :=
  ⟨CenterQuotient.assoc_of_central_left_inner hc,
    CenterQuotient.commutative_of_central_left_inner hc,
    CenterQuotient.one_mul, CenterQuotient.mul_one,
    CenterQuotient.inv_mul, CenterQuotient.mul_inv⟩

/-- Phillips--Stanovsky Theorem 1, with its original full-AIM contract. -/
theorem bruck_aim_class_at_most_two (haim : AIM (Q := Q)) : NilpotencyClassAtMostTwo Q :=
  bruck_central_left_inner_class_at_most_two haim.centralLeftInner

end Bruck.Loop

#print axioms Bruck.Loop.bruck_aim_class_at_most_two
#print axioms Bruck.Loop.project_eq_one_iff
#print axioms Bruck.Loop.displacement_square_zero
#print Bruck.Loop.bruck_aim_class_at_most_two

#print axioms Bruck.Loop.bruck_central_left_inner_class_at_most_two
#print Bruck.Loop.bruck_central_left_inner_class_at_most_two
