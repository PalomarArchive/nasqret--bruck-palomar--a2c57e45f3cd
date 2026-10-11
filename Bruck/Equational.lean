module

public import Bruck.Main

@[expose] public section

namespace Bruck.Loop
universe u
variable {Q : Type u} [Loop Q]

/-- The associator convention of Phillips--Stanovsky: (xy)z=(x(yz))a. -/
def associator (x y z : Q) := (x*(y*z))⁻¹*((x*y)*z)
def loopCommutator (x y : Q) := (y*x)⁻¹*(x*y)
 theorem associator_spec (x y z : Q) : (x*y)*z=(x*(y*z))*associator x y z := (lip' _ _).symm
 theorem associator_unique (x y z a : Q) (h : (x*y)*z=(x*(y*z))*a) : a=associator x y z := by
  apply left_cancel (x := x*(y*z))
  exact h.symm.trans (associator_spec x y z)
 theorem associator_central (haim : AIM (Q := Q)) (x y z : Q) : Central (associator x y z) := by
  apply (project_eq_one_iff _).mp
  simp only [associator, project_mul, project_inv, CenterQuotient.assoc haim,
    CenterQuotient.inv_mul]
 theorem loopCommutator_central (haim : AIM (Q := Q)) (x y : Q) : Central (loopCommutator x y) := by
  apply (project_eq_one_iff _).mp
  have hc := CenterQuotient.commutative haim (project x) (project y)
  simp only [loopCommutator, project_mul, project_inv, hc, CenterQuotient.inv_mul]

/-- The original nested-associator target under full `AIM`. This is not a
derivation of `AIM` from the historical finite generator-commutation axioms. -/
theorem original_waldmeister_target (haim : AIM (Q := Q)) (a b c d e : Q) :
    associator (associator a b c) d e=1 := by
  change (associator a b c*(d*e))⁻¹*((associator a b c*d)*e)=1
  rw [(associator_central haim a b c).left]
  exact inv_mul _

#print axioms original_waldmeister_target
#print axioms associator_central
#print axioms loopCommutator_central
end Bruck.Loop
