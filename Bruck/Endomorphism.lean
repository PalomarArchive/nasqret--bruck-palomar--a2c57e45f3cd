module

public import Bruck.Calculus

@[expose] public section

set_option linter.unusedSimpArgs false
namespace Bruck.Loop
universe u
variable {Q : Type u} [Loop Q]

/-- An automorphism commutes with its own displacement. -/
theorem Auto.disp_commute {alpha : Perm Q} (ha : Auto alpha) (x : Q) :
    alpha (disp alpha x)=disp alpha (alpha x) :=
  (ha (alpha x) x⁻¹).trans (congrArg (fun t => alpha (alpha x)*t) (ha.map_inv x))

/-- Right alternativity in the commutant fixes the displacement parameter. -/
theorem generator_fixes_displacement_of_central {u v : Q}
    (hc : CentralInner (lam u v)) (z : Q) :
    lam u v (disp (lam u v) z)=disp (lam u v) z := by
  let alpha := lam u v
  let f := disp alpha
  have ha : InnerAuto alpha := lam_innerAuto u v
  have hf : Endo f := disp_mul_of_central hc ha
  have hn (t : Q) : alpha (f t)=lam (f u) (f v) (f t) :=
    (ha.auto.disp_commute t).trans (hf.map_lam u v t)
  have ht : alpha (f v)=f v := by
    refine (hn v).trans ?_
    change (f u*f v)⁻¹*(f u*(f v*f v))=f v
    rw [← commutant_right_alt (displacement_commutant_of_central hc ha v), lip]
  have hv : f (f v)=1 := by
    change alpha (f v)*(f v)⁻¹=1
    rw [ht, mul_inv]
  have hprod := (cocycle_rigidity hf (displacement_commutant_of_central hc ha)
    (disp_right_cocycle_of_central hc ha) u v hv).1
  refine (hn z).trans ?_
  change (f u*f v)⁻¹*(f u*(f v*f z))=f z
  rw [← hprod, hf.map_mul, lip]

theorem displacement_square_zero_of_central {u v : Q}
    (hc : CentralInner (lam u v)) (z : Q) :
    disp (lam u v) (disp (lam u v) z)=1 := by
  change lam u v (disp (lam u v) z)*(disp (lam u v) z)⁻¹=1
  rw [generator_fixes_displacement_of_central hc, mul_inv]


theorem generator_fixes_displacement (haim : AIM (Q := Q)) (u v z : Q) :
    lam u v (disp (lam u v) z)=disp (lam u v) z :=
  generator_fixes_displacement_of_central (haim.centralInner (lam_inner u v)) z

theorem displacement_square_zero (haim : AIM (Q := Q)) (u v z : Q) :
    disp (lam u v) (disp (lam u v) z)=1 :=
  displacement_square_zero_of_central (haim.centralInner (lam_inner u v)) z

end Bruck.Loop
