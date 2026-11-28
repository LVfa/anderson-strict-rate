-- SPDX-License-Identifier: MIT
import Anderson

open Anderson.General

#print matrixW
#print normComplex
#print PhaseMoments
#print AngularPhaseMoments
#print rootFactor
#print matrixWorst
#check residual
#check window_indices
#check residual_one
#check rootFactor_of_zero
#check matrix_boundary_literal
#check matrix_boundary_energy_block
#check matrix_boundary_uniform
#check matrix_boundary_attains
#check matrix_boundary_sup_iff
#check matrix_boundary_strict_iff
#check boundaryExample_contact_moments
#check boundaryExample_all_contacts
#check boundaryExample_rho
#check boundaryExample_w_lt_opNorm
#check boundaryExample_worst_strict

-- Boundary criterion and the three-dimensional example.
#print axioms Anderson.General.lossless_prefix_data
#print axioms Anderson.General.orbitMoments_of_lossless_prefix
#print axioms Anderson.General.boundary_block_at_dimension
#print axioms Anderson.General.normComplex_eigen_iff
#print axioms Anderson.General.phaseMoments_of_orbitMoments
#print axioms Anderson.General.orbitMoments_of_phaseMoments
#print axioms Anderson.General.orbitMoments_attain
#print axioms Anderson.General.matrix_boundary_uniform
#print axioms Anderson.General.matrix_boundary_attains
#print axioms Anderson.General.matrix_boundary_strict_iff
#print axioms Anderson.General.matrix_boundary_sup_iff
#print axioms Anderson.General.matrix_boundary_sup_eq
#print axioms Anderson.General.matrix_boundary_energy_block
#print axioms Anderson.General.boundaryExample_matrixW
#print axioms Anderson.General.boundaryExample_all_contacts
#print axioms Anderson.General.boundaryExample_peripheral_iff
#print axioms Anderson.General.boundaryExample_contact_moments
#print axioms Anderson.General.boundaryExample_no_phase_moments
#print axioms Anderson.General.boundaryExample_worst_strict
#print axioms Anderson.General.boundaryExample_energy_seven
#print axioms Anderson.General.phaseMoments_iff_angular
#print axioms Anderson.General.matrix_boundary_literal
#print axioms Anderson.General.boundaryExample_spectrum
#print axioms Anderson.General.boundaryExample_rho
#print axioms Anderson.General.boundaryExample_w_lt_opNorm

-- Spectral-gap result and the four-dimensional rational case.
#check Anderson.General.matrix_AA_uniform
#check Anderson.General.matrix_AA_strict
#check Anderson.General.matrix_AA_residual_block
#check Anderson.General.rootFactor_of_zero
#check Anderson.anderson_four_dimensional
#check Anderson.rational_four_cycle
#check Anderson.rate_fourth_power_bracket

#print axioms Anderson.General.matrix_AA_uniform
#print axioms Anderson.General.matrix_AA_strict
#print axioms Anderson.General.matrix_AA_residual_block
#print axioms Anderson.General.rootFactor_of_zero
#print axioms Anderson.anderson_four_dimensional
#print axioms Anderson.rational_four_cycle
#print axioms Anderson.rate_fourth_power_bracket
