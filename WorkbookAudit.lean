module

import all Bruck
import all Bruck.Perm
import all Bruck.Loop
import all Bruck.Structure
import all Bruck.Generic
import all Bruck.Displacement
import all Bruck.Calculus
import all Bruck.Endomorphism
import all Bruck.Center
import all Bruck.Main
import all Bruck.Contract
import all Bruck.Equational
import all Bruck.Model8
meta import AxiomAudit


-- Fail the build on every unapproved transitive axiom, not just a changed log.
-- Import implementation constants, not proof-erased public module interfaces.
#audit_bruck_axioms

-- Generated names: Lean, not the source indexer, checks their existence.
#check Bruck.Loop.Auto.conj_L
#check Bruck.Loop.Auto.conj_R
#check Bruck.Loop.Auto.disp_commute
#check Bruck.Loop.Auto.of_left_normalizer
#check Bruck.Loop.CenterQuotient
#check Bruck.Loop.CenterQuotient.assoc
#check Bruck.Loop.CenterQuotient.commutative
#check Bruck.Loop.CenterQuotient.inv_mul
#check Bruck.Loop.CenterQuotient.mul_inv
#check Bruck.Loop.CenterQuotient.mul_one
#check Bruck.Loop.CenterQuotient.one_mul
#check Bruck.Loop.CenterRel
#check Bruck.Loop.Central.L_mul
#check Bruck.Loop.Central.inv
#check Bruck.Loop.Central.mul
#check Bruck.Loop.Central.one
#check Bruck.Loop.Central.translation_commute
#check Bruck.Loop.Endo.map_inv
#check Bruck.Loop.Endo.map_lam
#check Bruck.Loop.Endo.map_one
#check Bruck.Loop.L_bol
#check Bruck.Loop.L_inv
#check Bruck.Loop.L_square
#check Bruck.Loop.associator_central
#check Bruck.Loop.bruck_aim_class_at_most_two
#check Bruck.Loop.bruck_square
#check Bruck.Loop.centerRel_inv
#check Bruck.Loop.centerRel_mul
#check Bruck.Loop.centerRel_refl
#check Bruck.Loop.centerRel_symm
#check Bruck.Loop.centerRel_trans
#check Bruck.Loop.centerSetoid
#check Bruck.Loop.central_of_commutant_left
#check Bruck.Loop.central_of_translation_commute
#check Bruck.Loop.cocycle_rigidity
#check Bruck.Loop.common_displacement
#check Bruck.Loop.commutant_right_alt
#check Bruck.Loop.commutant_right_product_apply
#check Bruck.Loop.disp_mul
#check Bruck.Loop.disp_right_cocycle
#check Bruck.Loop.disp_unreversed_cocycle
#check Bruck.Loop.displacement_commutant
#check Bruck.Loop.displacement_square_zero
#check Bruck.Loop.exact_contract
#check Bruck.Loop.generator_disp_central
#check Bruck.Loop.generator_fixes_displacement
#check Bruck.Loop.gyrocomm
#check Bruck.Loop.inner_displacement_L
#check Bruck.Loop.inner_fixed_transport
#check Bruck.Loop.inv_inv
#check Bruck.Loop.lam_auto
#check Bruck.Loop.lam_inner
#check Bruck.Loop.lam_inverse_word
#check Bruck.Loop.left_alt
#check Bruck.Loop.lip
#check Bruck.Loop.lip'
#check Bruck.Loop.loopCommutator_central
#check Bruck.Loop.original_waldmeister_target
#check Bruck.Loop.project
#check Bruck.Loop.project_eq_one_iff
#check Bruck.Loop.project_lam
#check Bruck.Loop.project_surjective
#check Bruck.Loop.recover
#check Bruck.Loop.translation_square
#check Bruck.Loop.unreversed_cocycle_calculus
#check Bruck.Perm.factor_cocycle

-- Core contract and its transitive foundational axioms.
#print Bruck.Loop
#print Bruck.Loop.InMlt
#print Bruck.Loop.Inner
#print Bruck.Loop.AIM
#print Bruck.Loop.Central
#print Bruck.Loop.NilpotencyClassAtMostTwo
#print Bruck.Loop.exact_contract
/-- info: 'Bruck.Loop.bruck_aim_class_at_most_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bruck.Loop.bruck_aim_class_at_most_two
#print axioms Bruck.Loop.exact_contract
#print axioms Bruck.Loop.project_eq_one_iff
#print axioms Bruck.Loop.generator_fixes_displacement
#print axioms Bruck.Loop.unreversed_cocycle_calculus
#print axioms Bruck.Loop.original_waldmeister_target

-- The written generalizations and the full finite-model contract.
#check Bruck.cocycle_calculus
#check Bruck.bol_nuclei_of_commutant_left
#print Bruck.Loop.CentralInner
#print Bruck.Loop.CentralLeftInner
#check Bruck.Loop.bruck_central_left_inner_class_at_most_two
#check Bruck.Model8.model8_aim
#check Bruck.Model8.model8_class_at_most_two
#check Bruck.Model8.global_rip_fails
#check Bruck.Model8.twistOne_inner
#check Bruck.Model8.twistOne_not_auto
#print axioms Bruck.cocycle_calculus
#print axioms Bruck.bol_nuclei_of_commutant_left
#print axioms Bruck.Loop.bruck_central_left_inner_class_at_most_two
#print axioms Bruck.Model8.model8_aim
#print axioms Bruck.Model8.model8_class_at_most_two
#print axioms Bruck.Model8.global_rip_fails
#print axioms Bruck.Model8.twistOne_not_auto
