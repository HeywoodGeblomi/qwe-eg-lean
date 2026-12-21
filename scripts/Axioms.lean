import QWEEG
import Semaev
open QWEEG

-- M1 / T5: encoding soundness and its evaluation lemma.
#print axioms QWEEG.eval_wVec
#print axioms QWEEG.T5_encoding_soundness

-- Toy-group witness (smoke test).
#print axioms QWEEG.Witness.x5_eq
#print axioms QWEEG.Witness.wVec3_mem

-- M2 / T4 (i): run count.
#print axioms QWEEG.sqrtCeil_mono
#print axioms QWEEG.le_sqrtCeil_sq
#print axioms QWEEG.nat_sqrt_le_sqrtCeil
#print axioms QWEEG.sqrtCeil_le_nat_sqrt_succ
#print axioms QWEEG.runCount_mono
#print axioms QWEEG.good_card_ge
#print axioms QWEEG.run_count_suffices
#print axioms QWEEG.run_count_suffices_four

-- M2 / T4 (ii): error budget.
#print axioms QWEEG.pow_ge_of_rpow_le
#print axioms QWEEG.rpow_le_of_pow_ge
#print axioms QWEEG.error_budget_iff
#print axioms QWEEG.error_budget_runCount
#print axioms QWEEG.FiniteProb.prob_union_le
#print axioms QWEEG.FiniteProb.tail_le_choose_mul
#print axioms QWEEG.FiniteProb.robust_success_ge
#print axioms QWEEG.FiniteProb.robust_good_count_ge
#print axioms QWEEG.bernoulliProd_prob_all
#print axioms QWEEG.bernoulliProd_prob_all_succeed
#print axioms QWEEG.iid_error_budget
#print axioms QWEEG.iid_robust_success_ge

-- M2 / T4 (iii): stated gate/qubit bounds (finite arithmetic only).
#print axioms QWEEG.n32_eq_rpow
#print axioms QWEEG.gateBound_mono
#print axioms QWEEG.rvQubitBound_mono
#print axioms QWEEG.rvQubitBound_le_two_regev
#print axioms QWEEG.runCount_le_two_sqrt
#print axioms QWEEG.total_gates_le
#print axioms QWEEG.CircuitCostModel.total_gates_le

-- M3 / T1: recovery correctness (relative to the oracle).
#print axioms QWEEG.wVec_xIdx
#print axioms QWEEG.wVec_gIdx
#print axioms QWEEG.recoverVec_wVec
#print axioms QWEEG.T1_recovery_sound
#print axioms QWEEG.T1_recovers_discrete_log
#print axioms QWEEG.RecoveryWitness.recover_toy
#print axioms QWEEG.RecoveryWitness.recover_toy_eq

-- M4 / T2 + T3: success probability and robustness (wired to recover).
#print axioms QWEEG.good_iff
#print axioms QWEEG.goodCount_eq
#print axioms QWEEG.recover_eq_of_count
#print axioms QWEEG.count_bridge
#print axioms QWEEG.T2_recover_prob_nonrobust
#print axioms QWEEG.T2_recover_prob_robust
#print axioms QWEEG.T3_robust_filtering
#print axioms QWEEG.T3_robust_recovers_dlog

-- M5 / dual-lattice API.
#print axioms QWEEG.mem_dualLattice
#print axioms QWEEG.dualLattice_antitone
#print axioms QWEEG.self_le_flip_dualLattice_dualLattice
#print axioms QWEEG.self_le_dualLattice_dualLattice_of_flip
#print axioms QWEEG.dualLattice_dualLattice_of_basis
#print axioms QWEEG.dualQuotientMk_surjective

-- M5 / discrete-Gaussian layer + discharge.
#print axioms QWEEG.closeToCoset_of_mem
#print axioms QWEEG.closeToCoset_mono
#print axioms QWEEG.gaussianWeight_pos
#print axioms QWEEG.gaussianWeight_le_one
#print axioms QWEEG.SamplingModel.goodSample_of_sampling
#print axioms QWEEG.proxy_of_sampling

-- Frontier: real discrete Gaussian rho_s(L) + smoothing parameter.
#print axioms QWEEG.gaussianWeight_zero
#print axioms QWEEG.rhoSum_nonneg
#print axioms QWEEG.term_le_rhoSum
#print axioms QWEEG.rhoSum_pos
#print axioms QWEEG.rhoSum_summable_of_fintype
#print axioms QWEEG.smoothingParam_nonneg
#print axioms QWEEG.smoothingSet_subset
#print axioms QWEEG.smoothingParam_antitone
#print axioms QWEEG.DiscreteGaussianModel.rho_pos
#print axioms QWEEG.DiscreteGaussianModel.eta_nonneg

-- Rounding: discharge of the `hdecode` hypothesis of proxy_of_sampling.
#print axioms QWEEG.round_eq_of_abs_sub_lt_half
#print axioms QWEEG.roundVec_eq_of_norm_sub_lt_half
#print axioms QWEEG.closeToCoset_unique
#print axioms QWEEG.int_coord_eq_of_norm_sub_lt_one
#print axioms QWEEG.hdecode_of_structured
#print axioms QWEEG.proxy_of_sampling_structured
#print axioms QWEEG.goodSample_roundVec

-- Poisson summation for the Gaussian on Z^n and mass doubling.
#print axioms QWEEG.theta1_summable
#print axioms QWEEG.theta1_quarter_le
#print axioms QWEEG.thetaN_spec
#print axioms QWEEG.thetaN_quarter_le
#print axioms QWEEG.rhoSum_eucl
#print axioms QWEEG.rhoSum_eucl_summable
#print axioms QWEEG.rhoSum_two_mul_le

-- Banaszczyk tail bound and the discharge of SamplingModel.close.
#print axioms QWEEG.gaussianWeight_le_of_far
#print axioms QWEEG.two_mul_exp_neg_three_pi_div_four_le
#print axioms QWEEG.tailMass_le_of_doubling
#print axioms QWEEG.banaszczyk_of_doubling
#print axioms QWEEG.DiscreteGaussianModel.banaszczyk
#print axioms QWEEG.massDoubling_Zn
#print axioms QWEEG.banaszczyk_Zn
#print axioms QWEEG.zLatticeModel
#print axioms QWEEG.gaussProb_mono
#print axioms QWEEG.gaussProb_not_far_ge
#print axioms QWEEG.norm_le_eucl
#print axioms QWEEG.eucl_le_of_not_far
#print axioms QWEEG.closeToCoset_add_of_not_far
#print axioms QWEEG.GaussianSamplingModel.goodProb_ge
#print axioms QWEEG.GaussianSamplingModel.toSamplingModel
#print axioms QWEEG.GaussianSamplingModel.sampled_prob_ge
#print axioms QWEEG.GaussianSamplingModel.proxy_prob_ge

-- General lattices: parallelogram identity, coset bound, mass doubling, Banaszczyk.
#print axioms QWEEG.splitEquiv
#print axioms QWEEG.pairEquiv
#print axioms QWEEG.gaussianWeight_mul_parallelogram
#print axioms QWEEG.gaussianWeight_shift_le
#print axioms QWEEG.summable_gaussianWeight_shift
#print axioms QWEEG.GLattice.summable_mass
#print axioms QWEEG.GLattice.one_le_mass_zero
#print axioms QWEEG.GLattice.mass_add_lattice
#print axioms QWEEG.GLattice.mass_le_uniform
#print axioms QWEEG.GLattice.summable_half
#print axioms QWEEG.GLattice.mass_mul_mass
#print axioms QWEEG.GLattice.mass_mul_self_eq_sum_sq
#print axioms QWEEG.GLattice.mass_pow_four_le
#print axioms QWEEG.GLattice.mass_le_mass_zero
#print axioms QWEEG.GLattice.rhoSum_two_mul_le
#print axioms QWEEG.GLattice.massDoubling
#print axioms QWEEG.GLattice.banaszczyk
#print axioms QWEEG.GLattice.banaszczyk_coset
#print axioms QWEEG.norm_intVec_sq
#print axioms QWEEG.GLattice.ofEquiv
#print axioms QWEEG.banaszczyk_BZn
#print axioms QWEEG.mass_coset_le_BZn
#print axioms QWEEG.massDoubling_BZn

-- Shifted Gaussian Poisson identity on Z^n.
#print axioms QWEEG.tsum_pi_prod
#print axioms QWEEG.summable_shift_1d
#print axioms QWEEG.summable_dual_1d
#print axioms QWEEG.poisson_shift_1d
#print axioms QWEEG.poisson_shift_Zn

-- Probability layer over general lattices (Z^n layer is a specialization).
#print axioms QWEEG.sqrt_bound_of_not_far
#print axioms QWEEG.GLattice.mass_pos
#print axioms QWEEG.GLattice.cosetProb_nonneg
#print axioms QWEEG.GLattice.cosetProb_univ
#print axioms QWEEG.GLattice.cosetProb_mono
#print axioms QWEEG.GLattice.norm_err_le_of_not_far
#print axioms QWEEG.GLattice.cosetProb_not_far_ge
#print axioms QWEEG.GLattice.cosetProb_not_far_ge_zero
#print axioms QWEEG.GLattice.cosetProb_not_far_ge_of_mem
#print axioms QWEEG.GLattice.cosetProb_not_far_ge_of_mass_ge
#print axioms QWEEG.GLattice.std_norm
#print axioms QWEEG.LatticeSamplingModel.one_le_massRatio
#print axioms QWEEG.LatticeSamplingModel.closeToCoset_sample
#print axioms QWEEG.LatticeSamplingModel.typical_prob_ge
#print axioms QWEEG.LatticeSamplingModel.prob_ge_of_decode
#print axioms QWEEG.LatticeSamplingModel.goodProb_ge
#print axioms QWEEG.LatticeSamplingModel.massRatio_eq_one_of_shift_mem
#print axioms QWEEG.LatticeSamplingModel.goodProb_ge_of_shift_mem
#print axioms QWEEG.LatticeSamplingModel.goodProb_ge_of_shift_zero
#print axioms QWEEG.LatticeSamplingModel.goodProb_ge_of_mass_ge
#print axioms QWEEG.LatticeSamplingModel.gaussian
#print axioms QWEEG.LatticeSamplingModel.toSamplingModel
#print axioms QWEEG.LatticeSamplingModel.sampled_prob_ge
#print axioms QWEEG.LatticeSamplingModel.ofEquiv
#print axioms QWEEG.gaussProb_eq_cosetProb
#print axioms QWEEG.farSet_eucl_eq

-- Real-valued bounded-distance decoder and end-to-end recovery.
#print axioms QWEEG.bddDecode
#print axioms QWEEG.bddDecode_some
#print axioms QWEEG.bddDecode_spec
#print axioms QWEEG.bddDecode_eq_of_close
#print axioms QWEEG.recoverReal_of_decode
#print axioms QWEEG.LatticeSamplingModel.norm_sample_sub_center
#print axioms QWEEG.LatticeSamplingModel.prob_ge_of_subset
#print axioms QWEEG.LatticeSamplingModel.prob_ge_of_subset_of_shift_mem
#print axioms QWEEG.LatticeSamplingModel.prob_ge_of_subset_of_mass_ge
#print axioms QWEEG.LatticeSamplingModel.decode_sample
#print axioms QWEEG.LatticeSamplingModel.decode_prob_ge
#print axioms QWEEG.LatticeSamplingModel.recover_prob_ge
#print axioms QWEEG.LatticeSamplingModel.recover_prob_ge_of_shift_mem
#print axioms QWEEG.LatticeSamplingModel.recover_prob_ge_of_mass_ge
#print axioms QWEEG.LatticeSamplingModel.proxy_prob_ge_real
#print axioms QWEEG.readRound_intVec
#print axioms QWEEG.intVec_sub
#print axioms QWEEG.one_le_norm_intVec_sub
#print axioms QWEEG.intVec_injective
#print axioms QWEEG.intVec_image_sep
#print axioms QWEEG.LatticeSamplingModel.recover_prob_ge_int
#print axioms QWEEG.LatticeSamplingModel.recover_prob_ge_int_of_shift_mem

-- Regev/EG coset instance: embedded relation lattice.
#print axioms QWEEG.embed
#print axioms QWEEG.readEmbed
#print axioms QWEEG.embedSep
#print axioms QWEEG.readEmbed_embed
#print axioms QWEEG.embed_injective
#print axioms QWEEG.embedSep_nonneg
#print axioms QWEEG.embed_sub
#print axioms QWEEG.embedSep_le
#print axioms QWEEG.embed_image_sep
#print axioms QWEEG.GLattice.sep_le
#print axioms QWEEG.inv_sqrtK_le_embedSep
#print axioms QWEEG.regevCoset
#print axioms QWEEG.embed_wVec_mem
#print axioms QWEEG.dlog_of_mem
#print axioms QWEEG.regevModel
#print axioms QWEEG.dlog_of_model
#print axioms QWEEG.embed_recover
#print axioms QWEEG.regev_recover
#print axioms QWEEG.regev_recover_of_shift_mem
#print axioms QWEEG.regev_recover_of_mass_ge
#print axioms QWEEG.embed_refl
#print axioms QWEEG.readEmbed_refl
#print axioms QWEEG.embedSep_refl
#print axioms QWEEG.embed_recover_id

-- Smoothing over the dual lattice (β elimination given the Poisson identity).
#print axioms QWEEG.poisson_bounds
#print axioms QWEEG.dualMap
#print axioms QWEEG.dualMap_left
#print axioms QWEEG.dualMap_right
#print axioms QWEEG.dualEquiv
#print axioms QWEEG.dualVec
#print axioms QWEEG.dualPts
#print axioms QWEEG.dualPts_zero
#print axioms QWEEG.summable_dual
#print axioms QWEEG.absDet
#print axioms QWEEG.PoissonFor
#print axioms QWEEG.dualSmoothing
#print axioms QWEEG.IsSmooth
#print axioms QWEEG.one_le_dualRho
#print axioms QWEEG.absDet_pos
#print axioms QWEEG.PoissonFor.bounds
#print axioms QWEEG.PoissonFor.mass_zero
#print axioms QWEEG.PoissonFor.mass_mem_Icc
#print axioms QWEEG.PoissonFor.mass_ge
#print axioms QWEEG.gaussianWeight_inv_anti
#print axioms QWEEG.IsSmooth.mono
#print axioms QWEEG.isSmooth_of_lt
#print axioms QWEEG.IsSmooth.nonneg
#print axioms QWEEG.smooth_beta_eq
#print axioms QWEEG.smooth_beta_pos
#print axioms QWEEG.LatticeSamplingModel.goodProb_ge_of_smooth
#print axioms QWEEG.LatticeSamplingModel.recover_of_smooth
#print axioms QWEEG.regev_recover_of_smooth

-- Poisson identity for diagonal B (separable case).
#print axioms QWEEG.poisson_shift_diag
#print axioms QWEEG.diagLin
#print axioms QWEEG.diagLin_comp
#print axioms QWEEG.diagEquiv
#print axioms QWEEG.diagEquiv_apply
#print axioms QWEEG.diagEquiv_symm_apply
#print axioms QWEEG.det_diagEquiv
#print axioms QWEEG.absDet_diagEquiv
#print axioms QWEEG.dualMap_diagEquiv
#print axioms QWEEG.dualVec_diagEquiv
#print axioms QWEEG.poissonFor_diag
#print axioms QWEEG.LatticeSamplingModel.goodProb_ge_diag
#print axioms QWEEG.mass_ge_diag
#print axioms QWEEG.regev_recover_diag

-- General-B Poisson: Fourier transform of the quadratic-form Gaussian.
#print axioms QWEEG.integral_comp_B
#print axioms QWEEG.cpow_sq_half
#print axioms QWEEG.fourier_gaussian_std
#print axioms QWEEG.inner_dualMap
#print axioms QWEEG.gaussianWeight_inv
#print axioms QWEEG.fourier_gaussian_B

-- General-B Poisson: tiling of ℝⁿ and the periodization.
#print axioms QWEEG.intR
#print axioms QWEEG.cube
#print axioms QWEEG.tile
#print axioms QWEEG.measurableSet_tile
#print axioms QWEEG.measurableSet_cube
#print axioms QWEEG.mem_tile_iff
#print axioms QWEEG.iUnion_tile
#print axioms QWEEG.tile_disjoint
#print axioms QWEEG.preimage_tile
#print axioms QWEEG.setIntegral_tile
#print axioms QWEEG.setLIntegral_tile
#print axioms QWEEG.lintegral_unfold
#print axioms QWEEG.integral_unfold
#print axioms QWEEG.volume_cube
#print axioms QWEEG.hfun
#print axioms QWEEG.continuous_hfun
#print axioms QWEEG.toLp_add_intR
#print axioms QWEEG.hfun_shift
#print axioms QWEEG.hfun_shift_le
#print axioms QWEEG.summable_theta_B
#print axioms QWEEG.perB
#print axioms QWEEG.continuous_perB
#print axioms QWEEG.perB_add_intR
#print axioms QWEEG.perB_zero

-- General-B Poisson: descent to the torus.
#print axioms QWEEG.qT
#print axioms QWEEG.isQuotientMap_qT
#print axioms QWEEG.qT_eq
#print axioms QWEEG.qTC
#print axioms QWEEG.isQuotientMap_qTC
#print axioms QWEEG.perC
#print axioms QWEEG.perC_factors
#print axioms QWEEG.perT
#print axioms QWEEG.perT_qT
#print axioms QWEEG.mFourier_qT
#print axioms QWEEG.mFourier_qT_zero

-- General-B Poisson: Fourier coefficients, the identity, β-free corollaries.
#print axioms QWEEG.norm_toLp_le_of_cube
#print axioms QWEEG.ek
#print axioms QWEEG.continuous_ek
#print axioms QWEEG.norm_ek
#print axioms QWEEG.ek_add_intR
#print axioms QWEEG.mFourier_neg_qT
#print axioms QWEEG.cubeConst
#print axioms QWEEG.hfun_cube_le
#print axioms QWEEG.summable_cube_bound
#print axioms QWEEG.cube_bound_nonneg
#print axioms QWEEG.hfun_nonneg
#print axioms QWEEG.lintegral_cube_le
#print axioms QWEEG.tsum_cube_ne_top
#print axioms QWEEG.integrable_ek_hfun
#print axioms QWEEG.ekh
#print axioms QWEEG.norm_ekh
#print axioms QWEEG.continuous_ekh
#print axioms QWEEG.integral_ekh
#print axioms QWEEG.mFourierCoeff_perT
#print axioms QWEEG.poissonFor_general
#print axioms QWEEG.mass_ge_of_smooth
#print axioms QWEEG.mass_Icc_of_smooth
#print axioms QWEEG.LatticeSamplingModel.goodProb_ge_smooth
#print axioms QWEEG.regev_recover_smooth

-- Dual-coset geometry L*/ℤⁿ.
#print axioms QWEEG.dualLat
#print axioms QWEEG.dualLat_phi
#print axioms QWEEG.dualSet
#print axioms QWEEG.dualVec_add
#print axioms QWEEG.dualVec_injective
#print axioms QWEEG.CloseMod
#print axioms QWEEG.closeMod_add_int
#print axioms QWEEG.cosetProb_typ_smooth
#print axioms QWEEG.DualCosetModel
#print axioms QWEEG.DualCosetModel.sample
#print axioms QWEEG.DualCosetModel.yW
#print axioms QWEEG.DualCosetModel.eW
#print axioms QWEEG.DualCosetModel.wt
#print axioms QWEEG.DualCosetModel.prob
#print axioms QWEEG.DualCosetModel.summable_wt
#print axioms QWEEG.DualCosetModel.tsum_ind_eW
#print axioms QWEEG.DualCosetModel.prob_eq
#print axioms QWEEG.DualCosetModel.prob_univ
#print axioms QWEEG.DualCosetModel.prob_ge_of_fibre
#print axioms QWEEG.DualCosetModel.radius
#print axioms QWEEG.DualCosetModel.closeMod_of_typ
#print axioms QWEEG.DualCosetModel.closeMod_prob_ge
#print axioms QWEEG.DualCosetModel.closeMod_prob_ge_zero
#print axioms QWEEG.DualCosetModel.classProb
#print axioms QWEEG.DualCosetModel.classEquiv
#print axioms QWEEG.DualCosetModel.classProb_eq
#print axioms QWEEG.DualCosetModel.absDet_refl
#print axioms QWEEG.DualCosetModel.classProb_mem
#print axioms QWEEG.DualCosetModel.classProb_ratio
#print axioms QWEEG.DualCosetModel.band_avg
#print axioms QWEEG.DualCosetModel.classProb_avg

-- Multi-sample reduction: product measure, typed reduction contract, end to end.
#print axioms QWEEG.pi_all_ge
#print axioms QWEEG.DualCosetModel.tsum_wt
#print axioms QWEEG.DualCosetModel.pmf
#print axioms QWEEG.DualCosetModel.meas
#print axioms QWEEG.DualCosetModel.meas_apply
#print axioms QWEEG.DualCosetModel.jointProb
#print axioms QWEEG.DualCosetModel.joint_all_ge
#print axioms QWEEG.DualCosetModel.jointProb_nonneg
#print axioms QWEEG.DualCosetModel.joint_all_ge_union
#print axioms QWEEG.ReductionOracle
#print axioms QWEEG.ReductionOracle.recover
#print axioms QWEEG.ReductionOracle.recover_sound
#print axioms QWEEG.dlogEvent
#print axioms QWEEG.good_sub_dlog
#print axioms QWEEG.jointProb_mono
#print axioms QWEEG.regev_multi_recover
#print axioms QWEEG.regev_multi_recover_union
#print axioms QWEEG.regev_multi_recover_k

-- Integral basis: ℤⁿ ⊆ L*, det, and |L*/ℤⁿ| = |det B|.
#print axioms QWEEG.IsIntegral
#print axioms QWEEG.IsIntegral.col
#print axioms QWEEG.IsIntegral.col_spec
#print axioms QWEEG.IsIntegral.matT
#print axioms QWEEG.IsIntegral.dualIdx
#print axioms QWEEG.intVec_apply
#print axioms QWEEG.inner_intVec
#print axioms QWEEG.single_eq_intVec
#print axioms QWEEG.coord_eq_inner
#print axioms QWEEG.IsIntegral.intVec_dualIdx
#print axioms QWEEG.IsIntegral.dualVec_dualIdx
#print axioms QWEEG.IsIntegral.int_sub_dual
#print axioms QWEEG.IsIntegral.dualIdx_injective
#print axioms QWEEG.IsIntegral.dualVec_mem_int_iff
#print axioms QWEEG.IsIntegral.dualVec_sub
#print axioms QWEEG.IsIntegral.classes_iff
#print axioms QWEEG.IsIntegral.toMatrix_B
#print axioms QWEEG.IsIntegral.det_dualIdx
#print axioms QWEEG.IsIntegral.rangeEquiv
#print axioms QWEEG.IsIntegral.subtype_comp_rangeEquiv
#print axioms QWEEG.IsIntegral.card_dual_quot

-- Relation-lattice basis and finite coset uniformity (|L*/ℤⁿ| = |det B|).
#print axioms QWEEG.DualCosetModel.IsReps
#print axioms QWEEG.DualCosetModel.classProb_sum
#print axioms QWEEG.card_reps_eq_det
#print axioms QWEEG.DualCosetModel.classProb_uniform
#print axioms QWEEG.RelBasis
#print axioms QWEEG.RelBasis.isIntegral
#print axioms QWEEG.RelBasis.hZ
#print axioms QWEEG.RelBasis.model
#print axioms QWEEG.RelBasis.model_uniform
#print axioms QWEEG.RelBasis.model_closeMod
#print axioms QWEEG.RelBasis.regev_dual_multi_recover

-- Item 2: probabilistic reduction oracle.
#print axioms QWEEG.DualCosetModel.classTuple_prob_ge
#print axioms QWEEG.DualCosetModel.jointProb_inter_ge
#print axioms QWEEG.ProbReductionOracle.trigger_sub_dlog
#print axioms QWEEG.regev_prob_recover
#print axioms QWEEG.regev_prob_recover_union

-- Item 3: finite QFT measurement law.
#print axioms QWEEG.QFT.parseval
#print axioms QWEEG.QFT.qft_unitary
#print axioms QWEEG.QFT.measP_sum_one
#print axioms QWEEG.QFT.measP_gauss
#print axioms QWEEG.QFT.prob_ge_of_tvDist

-- Item 3 step 1: n-dimensional register (ZMod D)^n.
#print axioms QWEEG.QFT.prod_ortho
#print axioms QWEEG.QFT.parsevalN
#print axioms QWEEG.QFT.qftN_unitary
#print axioms QWEEG.QFT.measPn_sum_one
#print axioms QWEEG.QFT.measPn_gauss

-- Item 3 step 2: amplitude convention and corrected dictionary.
#print axioms QWEEG.QFT.gaussianWeight_sq
#print axioms QWEEG.QFT.sqrt_gaussianWeight
#print axioms QWEEG.QFT.fourier_gaussianWeight
#print axioms QWEEG.QFT.ampRho_dual_sq
#print axioms QWEEG.QFT.ampSqrtRho_dual_sq

-- Item 3 step 3: TV product subadditivity, coupling map, transfer.
#print axioms QWEEG.QFT.tvDist_prod_le
#print axioms QWEEG.QFT.pushforward_event
#print axioms QWEEG.QFT.tvDist_pushforward_le
#print axioms QWEEG.QFT.qft_recover_transfer
-- Wrap-around piece 1: primal ℓ² truncation bound, Ψ_trunc / Ψ_per.
#print axioms QWEEG.QFT.tvDist_sq_le_l2
#print axioms QWEEG.QFT.norm_normalize_sub_le
#print axioms QWEEG.QFT.tvDist_intensity_le
#print axioms QWEEG.QFT.l2_qftN_sub
#print axioms QWEEG.QFT.tvDist_measPn_le
#print axioms QWEEG.QFT.psiPer_eq_tsum
#print axioms QWEEG.QFT.tvDist_measPn_trunc_per
-- Wrap-around piece 2: exact Poisson rewrite of dftN Ψ_per.
#print axioms QWEEG.QFT.dft1_psiPer_unfold
#print axioms QWEEG.QFT.tsum_gauss_char_poisson
#print axioms QWEEG.QFT.dft1_psiPer_poisson
#print axioms QWEEG.QFT.dftN_prod
#print axioms QWEEG.QFT.dftN_psiPer_poisson
#print axioms QWEEG.QFT.dftN_psiPer_lattice
-- Wrap-around piece 3: cross terms, register image, explicit δ.
#print axioms QWEEG.QFT.tvDist_normalize_le
#print axioms QWEEG.QFT.le_tsum_gauss
#print axioms QWEEG.QFT.perG_tail
#print axioms QWEEG.QFT.sum_perG
#print axioms QWEEG.QFT.tvDist_cross_1d
#print axioms QWEEG.QFT.measPn_psiPer_prod
#print axioms QWEEG.QFT.tvDist_per_ref
#print axioms QWEEG.QFT.trunc_ratio_sq
#print axioms QWEEG.QFT.tvDist_trunc_per_explicit
#print axioms QWEEG.QFT.tvDist_qft_ref
#print axioms QWEEG.QFT.fiber_sum
#print axioms QWEEG.QFT.grid_mass_eq
#print axioms QWEEG.QFT.regImage_eq
-- Wrap-around piece 4: register pushforward, lift, QFT-law recovery with loss K·δ.
#print axioms QWEEG.QFT.meas_pi_pushEvent
#print axioms QWEEG.QFT.jointProb_reg_eq
#print axioms QWEEG.QFT.sample_eq_lift_add
#print axioms QWEEG.QFT.dualVec_refl
#print axioms QWEEG.QFT.dlogEvent_sub_reg
#print axioms QWEEG.QFT.regev_qft_recover
#print axioms QWEEG.QFT.regev_qft_recover_union
-- Coset generalization, piece 1: subgroup enumeration Ξ, coset cut, L = B·ℤⁿ coset state, collapse, L* form.
#print axioms QWEEG.QFT.sum_char_dot
#print axioms QWEEG.QFT.SubEnum.sum_char_annih
#print axioms QWEEG.QFT.SubEnum.dftN_cut
#print axioms QWEEG.QFT.DualDiv.modVec_idx_eq_iff
#print axioms QWEEG.QFT.latEnum
#print axioms QWEEG.QFT.latEnum_annih_iff
#print axioms QWEEG.QFT.latEnum_phase
#print axioms QWEEG.QFT.summable_gaussZ
#print axioms QWEEG.QFT.psiPer_fiber
#print axioms QWEEG.QFT.dftN_cosetPer
#print axioms QWEEG.QFT.cosetPer_eq_cut
#print axioms QWEEG.QFT.dftN_cosetPer_dual
-- Coset generalization, piece 2: averaging over v₀ (cross terms cancel), TV contraction, δ.
#print axioms QWEEG.QFT.SubEnum.sum_char_pair
#print axioms QWEEG.QFT.SubEnum.avgInt_eq
#print axioms QWEEG.QFT.SubEnum.shiftAvg_sum
#print axioms QWEEG.QFT.SubEnum.tvDist_shiftAvg_le
#print axioms QWEEG.QFT.SubEnum.measAvg_eq
#print axioms QWEEG.QFT.tvDist_avg_ref
-- Coset generalization, piece 3: general-B register law, class-uniformity term, hdual-free transfer.
#print axioms QWEEG.QFT.modVec_idx_class
#print axioms QWEEG.QFT.sample_eq_lift_addB
#print axioms QWEEG.QFT.cosetProb_reg
#print axioms QWEEG.QFT.regImageB_eq
#print axioms QWEEG.QFT.regLawB_sum
#print axioms QWEEG.QFT.tvDist_regLawB_shiftAvg
#print axioms QWEEG.QFT.tvDist_regLawB_measAvg
#print axioms QWEEG.QFT.jointProb_regB_eq
#print axioms QWEEG.QFT.dlogEvent_sub_regB
#print axioms QWEEG.QFT.regev_qft_recover_coset
#print axioms QWEEG.QFT.regev_qft_recover_coset_union
-- Coset generalization, piece 1 addendum: single-sum L* Poisson form.
#print axioms QWEEG.QFT.dualVec_coord
#print axioms QWEEG.QFT.classEquivZ
#print axioms QWEEG.QFT.dftN_cosetPer_Lstar
-- DualDiv from |det B| ∣ D (adjugate / Cramer) and the wired det-divisibility recovery theorems.
#print axioms QWEEG.QFT.det_dualIdx_eq
#print axioms QWEEG.QFT.natAbs_det_eq_absDet
#print axioms QWEEG.QFT.smul_mem_range_dualIdx
#print axioms QWEEG.QFT.dualDiv_of_dvd
#print axioms QWEEG.QFT.exists_nat_mul_absDet
#print axioms QWEEG.QFT.dvd_of_exists_nat_mul_absDet
#print axioms QWEEG.QFT.regev_qft_recover_det
#print axioms QWEEG.QFT.regev_qft_recover_det_union
#print axioms QWEEG.QFT.regev_qft_recover_det_real
-- Discharge 1: canonical representatives of ℤⁿ/range(Bᵀ) via Quotient.out.
#print axioms QWEEG.finite_dualQuot
#print axioms QWEEG.canonN_eq_absDet
#print axioms QWEEG.canonReps_spec
#print axioms QWEEG.DualCosetModel.canonIsReps
#print axioms QWEEG.regev_prob_recover_canon
#print axioms QWEEG.regev_prob_recover_union_canon
#print axioms QWEEG.regev_qft_recover_det_canon
#print axioms QWEEG.regev_qft_recover_det_union_canon
-- Discharge 2: mod-ℤⁿ-invariant oracle, hinv derived.
#print axioms QWEEG.InvProbReductionOracle.hinv
#print axioms QWEEG.InvProbReductionOracle.ofInv
#print axioms QWEEG.regev_qft_recover_det_inv
#print axioms QWEEG.regev_qft_recover_det_union_inv
-- Discharge 3: explicit grid smoothing ε' = (1 + wrapTail(√2t/D))ⁿ − 1, and combined final theorems.
#print axioms QWEEG.dualMap_scalar
#print axioms QWEEG.tsum_gauss_eq_one_add_wrapTail
#print axioms QWEEG.rhoSum_dualPts_scalar
#print axioms QWEEG.isSmooth_grid
#print axioms QWEEG.isSmooth_grid_model
#print axioms QWEEG.regev_qft_recover_det_final
#print axioms QWEEG.regev_qft_recover_det_union_final
-- Item 4 (arbitrary D), piece A: modulated general-B Poisson identity on the torus; hD-free L* form.
#print axioms QWEEG.continuous_perBM
#print axioms QWEEG.integral_ekhM
#print axioms QWEEG.mFourierCoeff_perTM
#print axioms QWEEG.poissonMod_general
#print axioms QWEEG.dftN_cosetPer_Lstar_general
-- Option A: radius-margin oracle (Margin.lean).
#print axioms QWEEG.DualCosetModel.marginRadius_eq
#print axioms QWEEG.MarginProbReductionOracle.recover_of_spec
#print axioms QWEEG.MarginProbReductionOracle.recover_sample
#print axioms QWEEG.mem_qftEventM
-- Part 1: v0-averaging over Z^n/L without D·L* ⊆ Z^n (AvgL.lean).
#print axioms QWEEG.mem_of_dChar
#print axioms QWEEG.sum_dChar_canon
#print axioms QWEEG.label_eq_iff
#print axioms QWEEG.avgIntL_eq
#print axioms QWEEG.measAvgL_eq
#print axioms QWEEG.measAvgL_sum
-- Parts 2-3: off-grid modulation shift, second moment, grid-mismatch TV (Mismatch.lean).
#print axioms QWEEG.dftN_offState_shift
#print axioms QWEEG.measPn_offState_shift
#print axioms QWEEG.tvDist_shift
#print axioms QWEEG.moment_pt
#print axioms QWEEG.second_moment_le
#print axioms QWEEG.norm_offPhase_sub_one_sq
#print axioms QWEEG.tvDist_offState_le
#print axioms QWEEG.tvDist_offState_ref
-- Part 3: hD-free transfer with the margin oracle (RecoverG.lean).
#print axioms QWEEG.modState_eq_offState
#print axioms QWEEG.modVec_round_class
#print axioms QWEEG.regImageG_eq
#print axioms QWEEG.regLawG_sum
#print axioms QWEEG.tvDist_mixG_le
#print axioms QWEEG.tvDist_regLawG_mix
#print axioms QWEEG.measAvgL_eq_mix
#print axioms QWEEG.tvDist_regLawG_measAvgL
#print axioms QWEEG.norm_offErr_le
#print axioms QWEEG.lift_regMapG_close
#print axioms QWEEG.jointProb_regG_eq
#print axioms QWEEG.jointProb_all_ge_union_set
#print axioms QWEEG.trigger_sub_qftEventM
#print axioms QWEEG.margin_model_ge
#print axioms QWEEG.margin_model_ge_union
#print axioms QWEEG.regev_qft_recover_margin
#print axioms QWEEG.regev_qft_recover_margin_union
-- Tightened grid mismatch O(√n·t/D) (MismatchTight.lean).
#print axioms QWEEG.tvDist_measPn_le_of_l2_eq
#print axioms QWEEG.sum_wTr_ge
#print axioms QWEEG.sum_centered_zero
#print axioms QWEEG.centered_var_le
#print axioms QWEEG.cross_centered_zero
#print axioms QWEEG.diag_centered_le
#print axioms QWEEG.quad_centered_le
#print axioms QWEEG.measPn_const_mul
#print axioms QWEEG.norm_cPhase_offPhase_sub_one_sq
#print axioms QWEEG.tvDist_offState_le'
#print axioms QWEEG.tvDist_offState_ref'
#print axioms QWEEG.tsum_gauss_eq_theta
#print axioms QWEEG.mismatchQFT'_le
#print axioms QWEEG.tvDist_regLawG_measAvgL'
#print axioms QWEEG.regev_qft_recover_margin'
#print axioms QWEEG.regev_qft_recover_margin_union'
-- Explicit relation-lattice basis for a DLP instance (RelBasisExplicit.lean).
#print axioms QWEEG.eval_base_eq
#print axioms QWEEG.mem_relationLattice_iff
#print axioms QWEEG.dot_intShear
#print axioms QWEEG.shearEquiv_intVec
#print axioms QWEEG.det_shearEquiv
#print axioms QWEEG.relBasisOfExp
#print axioms QWEEG.relBasisOfExp_B
#print axioms QWEEG.absDet_relBasisOfExp
#print axioms QWEEG.relBasisOfZpowers
#print axioms QWEEG.absDet_relBasisOfZpowers
#print axioms QWEEG.canonN_relBasisOfZpowers
#print axioms QWEEG.gridP_apply
#print axioms QWEEG.regev_qft_recover_margin'_rel
#print axioms QWEEG.regev_qft_recover_margin_union'_rel
#print axioms QWEEG.regev_qft_recover_margin'_explicit
#print axioms QWEEG.regev_qft_recover_margin_union'_explicit
-- General-index relation basis, L = ker φ (RelBasisGeneral.lean).
#print axioms QWEEG.mem_relSub
#print axioms QWEEG.range_eval_finite
#print axioms QWEEG.card_quot_relSub
#print axioms QWEEG.finite_quot_relSub
#print axioms QWEEG.finrank_relSub
#print axioms QWEEG.relSubBasis
#print axioms QWEEG.matLin_intVec
#print axioms QWEEG.det_matLin
#print axioms QWEEG.absDet_matEquiv
#print axioms QWEEG.natAbs_det_relMat
#print axioms QWEEG.det_relMat_ne
#print axioms QWEEG.relBasisGeneral
#print axioms QWEEG.absDet_relBasisGeneral
#print axioms QWEEG.canonN_relBasisGeneral
#print axioms QWEEG.range_eval_eq_zpowers
#print axioms QWEEG.imCard_eq_orderOf
#print axioms QWEEG.canonN_relBasisOfZpowers_eq_imCard
#print axioms QWEEG.regev_qft_recover_margin'_general
#print axioms QWEEG.regev_qft_recover_margin_union'_general

-- Item 2 step 1: numeric discharge of the side conditions (NumericDischarge.lean).
#print axioms QWEEG.exp_le_inv_one_sub
#print axioms QWEEG.pow_mul_exp_neg_le
#print axioms QWEEG.pow_one_add_sub_one_le
#print axioms QWEEG.wrapTail_le_geom
#print axioms QWEEG.wrapTail_le_four
#print axioms QWEEG.isSmooth_refl_smEps
#print axioms QWEEG.smEps_le
#print axioms QWEEG.gridEps_le
#print axioms QWEEG.ratio_le_of_small
#print axioms QWEEG.exp_neg_pi_le
#print axioms QWEEG.theta1_one_le
#print axioms QWEEG.tsum_gauss_le_two_mul
#print axioms QWEEG.cMis_le
#print axioms QWEEG.deltaQFT_le
#print axioms QWEEG.deltaMargin'_le
#print axioms QWEEG.DC_ge
#print axioms QWEEG.exp_σC
#print axioms QWEEG.exp_tC
#print axioms QWEEG.exp_DC
#print axioms QWEEG.epsC_le
#print axioms QWEEG.K_mul_epsC_le
#print axioms QWEEG.epsC_le_sixth
#print axioms QWEEG.gridEpsC_le
#print axioms QWEEG.K_mul_deltaMarginC_le
#print axioms QWEEG.hsmC
#print axioms QWEEG.factorC_ge
#print axioms QWEEG.cosetC_le
#print axioms QWEEG.regev_qft_recover_concrete_union
#print axioms QWEEG.regev_qft_recover_concrete
#print axioms QWEEG.regev_qft_recover_concrete_pos

-- Item 2 step 2(a): geometric reduction (GeometricReduction.lean).
#print axioms QWEEG.norm_sq_le_embSq
#print axioms QWEEG.coord_sq_le_embSq
#print axioms QWEEG.inner_dualVec_int
#print axioms QWEEG.inner_dualVec_add_int
#print axioms QWEEG.Sep.of_classes
#print axioms QWEEG.sep_of_gen
#print axioms QWEEG.canonE_spec
#print axioms QWEEG.embSq_canon_le
#print axioms QWEEG.short_mem_canon
#print axioms QWEEG.span_of_canon
#print axioms QWEEG.decodeW_spec
#print axioms QWEEG.muE_sq
#print axioms QWEEG.geomOracle
#print axioms QWEEG.geomOracle_reduce
#print axioms QWEEG.Sep.mono_gap
#print axioms QWEEG.geomOracle_mem_S_of_gen
#print axioms QWEEG.geomOracleC
#print axioms QWEEG.regev_qft_recover_geom_union
#print axioms QWEEG.regev_qft_recover_geom

-- Item 2 step 2: rescaled regime, hpar proved (ScaledRegime.lean).
#print axioms QWEEG.tS_pos
#print axioms QWEEG.tS_ge_main
#print axioms QWEEG.sqrt_nK_le_y
#print axioms QWEEG.tS_le
#print axioms QWEEG.tS_sq_ge
#print axioms QWEEG.DS_ge
#print axioms QWEEG.tS_le_DS
#print axioms QWEEG.exp_tS
#print axioms QWEEG.exp_DS
#print axioms QWEEG.gridEpsS_le
#print axioms QWEEG.mismatch_budget
#print axioms QWEEG.K_mul_deltaMarginS_le
#print axioms QWEEG.cosetS_le
#print axioms QWEEG.rhoS_pos
#print axioms QWEEG.TS_pos
#print axioms QWEEG.marginRadius_dlpModelS
#print axioms QWEEG.hpar_scaled
#print axioms QWEEG.regev_qft_recover_scaled_union
#print axioms QWEEG.regev_qft_recover_scaled
#print axioms QWEEG.hpar_modelS
#print axioms QWEEG.geomOracleS
#print axioms QWEEG.regev_qft_recover_geom_scaled_union
#print axioms QWEEG.regev_qft_recover_geom_scaled

-- PredBound: p_red lower bound.
#print axioms QWEEG.far_of_fract
#print axioms QWEEG.exists_far_nat_multiple
#print axioms QWEEG.exists_far_multiple
#print axioms QWEEG.mem_of_inner_int
#print axioms QWEEG.dualVec_zsmul
#print axioms QWEEG.exists_far_class
#print axioms QWEEG.dualVec_classIdx
#print axioms QWEEG.classIdx_reps
#print axioms QWEEG.two_mul_card_badSet_le
#print axioms QWEEG.card_shortBox
#print axioms QWEEG.mem_shortBox
#print axioms QWEEG.card_compl_sep_le
#print axioms QWEEG.density_sep_ge
#print axioms QWEEG.geomOracle_p_red_ge_of
#print axioms QWEEG.badSet_half
#print axioms QWEEG.geomOracle_p_red_ge
#print axioms QWEEG.muE_TS
#print axioms QWEEG.geomOracleS_p_red_ge
#print axioms QWEEG.regev_qft_recover_final

-- DminBound: bad fraction from d_min.
#print axioms QWEEG.card_near_le
#print axioms QWEEG.exists_exact_denom
#print axioms QWEEG.classIdx_add_injective
#print axioms QWEEG.card_badSet_le_of_denom
#print axioms QWEEG.card_badSet_le_dmin
#print axioms QWEEG.geomOracle_p_red_ge_dmin
#print axioms QWEEG.canonN_relC
#print axioms QWEEG.geomOracleS_p_red_ge_dmin
#print axioms QWEEG.regev_qft_recover_dmin
#print axioms QWEEG.regev_qft_recover_prime

-- LLLGamma: non-vacuous LLL-gamma corollaries.
#print axioms QWEEG.two_pow_mul_b_sq_le
#print axioms QWEEG.lll_loss_sq_le
#print axioms QWEEG.regev_qft_recover_lll
#print axioms QWEEG.gamma_le_of_sq
#print axioms QWEEG.hM_lll16
#print axioms QWEEG.loss_lll16
#print axioms QWEEG.kS_lll16
#print axioms QWEEG.p_red_lll16
#print axioms QWEEG.regev_qft_recover_lll16

-- LLLReduced: Gram-Schmidt facts and the LLL approximation bound.
#print axioms QWEEG.gs_expand
#print axioms QWEEG.norm_sq_sum_orth
#print axioms QWEEG.norm_sq_eq_gs
#print axioms QWEEG.inner_b_gso_lt
#print axioms QWEEG.inner_b_gso_self
#print axioms QWEEG.gs_le_norm_of_coeff
#print axioms QWEEG.siegel_of_lll
#print axioms QWEEG.siegel_chain
#print axioms QWEEG.sum_Iio_two_pow
#print axioms QWEEG.lll_norm_le_self
#print axioms QWEEG.lll_norm_le
#print axioms QWEEG.exists_coeff_high
#print axioms QWEEG.lll_approx

-- LLLExists: unimodular steps and existence of LLL-reduced bases.
#print axioms QWEEG.gso_sub_mem
#print axioms QWEEG.inner_gso_span
#print axioms QWEEG.gso_unique
#print axioms QWEEG.gso_congr
#print axioms QWEEG.span_eq_of_tri
#print axioms QWEEG.gso_tri
#print axioms QWEEG.gso_swap_lt
#print axioms QWEEG.gso_swap_gt
#print axioms QWEEG.gso_swap_k
#print axioms QWEEG.norm_gso_swap_k
#print axioms QWEEG.norm_gso_swap_k1_le
#print axioms QWEEG.exists_row_reduce
#print axioms QWEEG.spans_swap
#print axioms QWEEG.exists_size_reduced
#print axioms QWEEG.norm_sq_le_of_size_reduced
#print axioms QWEEG.exists_lll_reduced
#print axioms QWEEG.embMap_norm_sq
#print axioms QWEEG.mem_shortBox_of_abs
#print axioms QWEEG.embMap_finite
#print axioms QWEEG.spans_stdBasis
#print axioms QWEEG.linInd_of_spans
#print axioms QWEEG.coe_basisOfSpans
#print axioms QWEEG.primitive_castAdd
#print axioms QWEEG.lllBasis_spec
#print axioms QWEEG.lllSolver
#print axioms QWEEG.lllSolver_gamma_sq
#print axioms QWEEG.one_le_lllGamma
#print axioms QWEEG.regev_qft_recover_lllC
#print axioms QWEEG.lllGamma16_sq
#print axioms QWEEG.regev_qft_recover_lll16C
#print axioms QWEEG.regev_qft_recover_prime_lll
#print axioms QWEEG.regev_qft_recover_prime_lll16
#print axioms QWEEG.isOfFinOrder_of_orderOf_prime
#print axioms QWEEG.isOfFinOrder_of_mem_zpowers'
#print axioms QWEEG.regev_qft_recover_cyclic_lll
#print axioms QWEEG.regev_qft_recover_cyclic_lll16
#print axioms QWEEG.canonN_relBasisOfZpowers_eq_relC
#print axioms QWEEG.Kn
#print axioms QWEEG.sMs
#print axioms QWEEG.one_le_Kn
#print axioms QWEEG.sqrt_two_pow_le
#print axioms QWEEG.delta_gen_le_one
#print axioms QWEEG.one_le_two_pow_nat
#print axioms QWEEG.hM_gen
#print axioms QWEEG.hbq_gen
#print axioms QWEEG.two_sqrt_two_lam_le
#print axioms QWEEG.loss_Kn
#print axioms QWEEG.kS_gen_eq
#print axioms QWEEG.kS_le_gen
#print axioms QWEEG.regev_qft_recover_lllN
#print axioms QWEEG.regev_qft_recover_prime_lllN
#print axioms QWEEG.regev_qft_recover_cyclic_lllN
#print axioms QWEEG.lllN_example_bound
#print axioms QWEEG.lllN_example_kS

-- ---------------------------------------------------------------------------
-- Semaev summation-polynomial degree wall (Semaev/, zero Mathlib dependencies).
-- ---------------------------------------------------------------------------
#print axioms Semaev.S2_antisymm
#print axioms Semaev.S3_swap01
#print axioms Semaev.S3_swap12
#print axioms Semaev.S3_swap02
#print axioms Semaev.det_HMat_eq_pow_mul_sylvesterDet
#print axioms Semaev.quadRes_mul
#print axioms Semaev.quadRes_sq_linear
#print axioms Semaev.S_degInLe_and_topCoeff
#print axioms Semaev.S_ne_zero
#print axioms Semaev.S_hasDegIn
#print axioms Semaev.S_degIn_eq
#print axioms Semaev.S3_degIn_eq
#print axioms Semaev.S4_degIn_eq
#print axioms Semaev.S5_degIn_eq
#print axioms Semaev.decomposition_var_deg_eq
#print axioms Semaev.semaev_degree_doubling
#print axioms Semaev.semaev_degree_strict_mono
#print axioms Semaev.bezout_degree_wall
#print axioms Semaev.macaulay_degree_wall
#print axioms Semaev.macaulay_wall_lower_bounds

-- Semaev S₄ relation lattice, self-isotropy, and unimodular rank-68 certificate.
#print axioms Semaev.Q4_of_completion
#print axioms Semaev.sylvesterDet_two
#print axioms Semaev.S4_res2_completion
#print axioms Semaev.S4_eq_completion_poly
#print axioms Semaev.S4_coeffIn_eq
#print axioms Semaev.Q4_vanishes_on_S4_eval
#print axioms Semaev.Q4_vanishes_on_S4_int_b7
#print axioms Semaev.Q4_vanishes_on_S4
#print axioms Semaev.Q4_vanishes_on_S4_b7
#print axioms Semaev.monom4_deg_eq_four
#print axioms Semaev.weight4_class_counts
#print axioms Semaev.Q4_vec_support_size
#print axioms Semaev.Q4_vec_weight2
#print axioms Semaev.w_vec_support_size
#print axioms Semaev.w_vec_weight0
#print axioms Semaev.M_Bez_symm
#print axioms Semaev.M_Bez_weight_graded
#print axioms Semaev.M_Bez_mul_w
#print axioms Semaev.Q4_dot_w
#print axioms Semaev.w_in_radical_of_ker_Q4
#print axioms Semaev.KB_in_ker_Q4
#print axioms Semaev.R_ker_eq_pairing
#print axioms Semaev.w_ker_ne_zero
#print axioms Semaev.R_ker_mul_w_ker
#print axioms Semaev.R68_inv_mul_R68
#print axioms Semaev.R68_mul_R68_inv
#print axioms Semaev.R68_ker_trivial
#print axioms Semaev.R68_ker_trivial_int
#print axioms Semaev.R_ker_radical_eq_span_w_ker
#print axioms Semaev.R_ker_radical_eq_span_w_ker_int

-- Semaev S₄ relation lattice completion: Gap 2 (uniqueness), Gap 5 (ζ₃ equivariance), Gap 6 (degree-wall non-escape).
#print axioms Semaev.Q4_vec_dot_veronese4_int
#print axioms Semaev.Q4_vec_vanishes_on_s4Veronese4_int
#print axioms Semaev.V69_inv_mul_V69_mod13
#print axioms Semaev.V69_ker_mod13
#print axioms Semaev.padic_descent_int
#print axioms Semaev.V69_ker_trivial_int
#print axioms Semaev.Q4_unique_on_sampleTriples
#print axioms Semaev.Q4_unique_over_int
#print axioms Semaev.Q4_relation_lattice_iff
#print axioms Semaev.S3_eval_eq_s4v2
#print axioms Semaev.S3_zeta_equivariant
#print axioms Semaev.s4v2_zeta_equivariant
#print axioms Semaev.s4v1_zeta_equivariant
#print axioms Semaev.s4v0_zeta_invariant
#print axioms Semaev.s4Pi_zeta_invariant
#print axioms Semaev.s4a0_zeta_weight
#print axioms Semaev.s4a1_zeta_weight
#print axioms Semaev.s4a2_zeta_weight
#print axioms Semaev.s4a3_zeta_weight
#print axioms Semaev.s4a4_zeta_weight
#print axioms Semaev.S4_zeta_invariant
#print axioms Semaev.veronese4_zeta_weight
#print axioms Semaev.s4Veronese4_zeta_weight
#print axioms Semaev.Q4_zeta_equivariant
#print axioms Semaev.semaev_j0_relation_and_degree_wall
#print axioms Semaev.semaev_b7_relation_lattice_and_degree_wall
