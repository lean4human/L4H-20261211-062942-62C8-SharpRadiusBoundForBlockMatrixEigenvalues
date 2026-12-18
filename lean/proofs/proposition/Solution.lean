import Mathlib
import Target

open scoped BigOperators ComplexOrder

private noncomputable def l4h_L (r ε : ℝ) : ℝ := r + r ^ 2 / ε

private noncomputable def l4h_t (r ε : ℝ) : ℝ := r ^ 2 / l4h_L r ε

private noncomputable def l4h_A (r ε : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![(l4h_L r ε : ℂ), (r : ℂ), (l4h_t r ε : ℂ)]

private noncomputable def l4h_B (r ε : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![(l4h_L r ε : ℂ), (l4h_t r ε : ℂ), (r : ℂ)]

private noncomputable def l4h_N (r : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, (r : ℂ), 0], ![0, 0, (r : ℂ)], ![(r : ℂ), 0, 0]]

private noncomputable def l4h_Z (r ε : ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i =>
    match i with
    | Sum.inl a =>
      (Matrix.of ![![((Real.sqrt (l4h_L r ε) : ℝ) : ℂ), 0, 0],
                   ![0, ((Real.sqrt r : ℝ) : ℂ), 0],
                   ![0, 0, ((Real.sqrt (l4h_t r ε) : ℝ) : ℂ)]]) a
    | Sum.inr a =>
      (Matrix.of ![![0, 0, ((Real.sqrt (l4h_L r ε) : ℝ) : ℂ)],
                   ![((Real.sqrt (l4h_t r ε) : ℝ) : ℂ), 0, 0],
                   ![0, ((Real.sqrt r : ℝ) : ℂ), 0]]) a

private def l4h_equiv : Fin 2 × Fin 3 ≃ Fin 3 ⊕ Fin 3 where
  toFun p :=
    match p with
    | (⟨0, _⟩, ⟨0, _⟩) => Sum.inl 0
    | (⟨1, _⟩, ⟨0, _⟩) => Sum.inr 1
    | (⟨0, _⟩, ⟨1, _⟩) => Sum.inl 1
    | (⟨1, _⟩, ⟨1, _⟩) => Sum.inr 2
    | (⟨0, _⟩, ⟨2, _⟩) => Sum.inl 2
    | (⟨1, _⟩, ⟨2, _⟩) => Sum.inr 0
  invFun s :=
    match s with
    | Sum.inl ⟨0, _⟩ => (0, 0)
    | Sum.inr ⟨1, _⟩ => (1, 0)
    | Sum.inl ⟨1, _⟩ => (0, 1)
    | Sum.inr ⟨2, _⟩ => (1, 1)
    | Sum.inl ⟨2, _⟩ => (0, 2)
    | Sum.inr ⟨0, _⟩ => (1, 2)
  left_inv p := by
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> rfl
  right_inv s := by
    rcases s with a | a <;> fin_cases a <;> rfl

private noncomputable def l4h_blocks (r ε : ℝ) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => !![(l4h_L r ε : ℂ), (r : ℂ); (r : ℂ), (l4h_t r ε : ℂ)]
  | ⟨1, _⟩ => !![(r : ℂ), (r : ℂ); (r : ℂ), (r : ℂ)]
  | ⟨2, _⟩ => !![(l4h_t r ε : ℂ), (r : ℂ); (r : ℂ), (l4h_L r ε : ℂ)]

private lemma l4h_L_pos {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) : 0 < l4h_L r ε := by
  unfold l4h_L
  positivity

private lemma l4h_t_pos {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) : 0 < l4h_t r ε := by
  unfold l4h_t
  have hL := l4h_L_pos hr hε
  positivity

private lemma l4h_L_mul_t {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    l4h_L r ε * l4h_t r ε = r ^ 2 := by
  unfold l4h_t
  have hL : l4h_L r ε ≠ 0 := ne_of_gt (l4h_L_pos hr hε)
  field_simp

private lemma l4h_M_eq_Z_mul_Z_conj {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    Matrix.fromBlocks (l4h_A r ε) (l4h_N r) (l4h_N r).conjTranspose (l4h_B r ε) =
      l4h_Z r ε * (l4h_Z r ε).conjTranspose := by
  have hL : 0 ≤ l4h_L r ε := le_of_lt (l4h_L_pos hr hε)
  have ht : 0 ≤ l4h_t r ε := le_of_lt (l4h_t_pos hr hε)
  have hr0 : 0 ≤ r := le_of_lt hr
  have hLt : l4h_L r ε * l4h_t r ε = r ^ 2 := l4h_L_mul_t hr hε
  have hsqrtL : Real.sqrt (l4h_L r ε) * Real.sqrt (l4h_L r ε) = l4h_L r ε :=
    Real.mul_self_sqrt hL
  have hsqrtt : Real.sqrt (l4h_t r ε) * Real.sqrt (l4h_t r ε) = l4h_t r ε :=
    Real.mul_self_sqrt ht
  have hsqrtr : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr0
  have hsqrtLt : Real.sqrt (l4h_L r ε) * Real.sqrt (l4h_t r ε) = r := by
    rw [← Real.sqrt_mul hL, hLt, Real.sqrt_sq hr0]
  have hsqrttL : Real.sqrt (l4h_t r ε) * Real.sqrt (l4h_L r ε) = r := by
    rw [mul_comm, hsqrtLt]
  ext i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.fromBlocks, l4h_A, l4h_B, l4h_N, l4h_Z, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_three] <;>
    norm_cast <;>
    first | exact hsqrtL.symm | exact hsqrtt.symm | exact hsqrtr.symm
          | exact hsqrtLt.symm | exact hsqrttL.symm

private lemma l4h_M_posSemidef {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    (Matrix.fromBlocks (l4h_A r ε) (l4h_N r) (l4h_N r).conjTranspose (l4h_B r ε)).PosSemidef := by
  rw [l4h_M_eq_Z_mul_Z_conj hr hε]
  simpa [Matrix.conjTranspose_conjTranspose] using
    Matrix.posSemidef_conjTranspose_mul_self (l4h_Z r ε).conjTranspose

private lemma l4h_N_normal (r : ℝ) :
    (l4h_N r).conjTranspose * l4h_N r = l4h_N r * (l4h_N r).conjTranspose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [l4h_N, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]

private lemma l4h_charpoly_N (r : ℝ) :
    Matrix.charpoly (l4h_N r) = Polynomial.X ^ 3 - Polynomial.C ((r : ℂ) ^ 3) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix, l4h_N]
  ring

private lemma l4h_N_roots_bound {r : ℝ} (hr : 0 < r) :
    ∀ z : ℂ, Polynomial.eval z (Matrix.charpoly (l4h_N r)) = 0 → ‖z - 0‖ ≤ r := by
  intro z hz
  rw [l4h_charpoly_N, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hz
  rw [sub_zero]
  have hnorm : ‖z‖ ^ 3 = r ^ 3 := by
    have h1 : ‖z ^ 3‖ = ‖((r : ℂ) ^ 3)‖ := congrArg norm hz
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr)] at h1
    exact h1
  have hle : ‖z‖ ≤ r := by
    by_contra hlt
    push Not at hlt
    have h1 : r ^ 3 < ‖z‖ ^ 3 := by gcongr
    linarith
  exact hle

private lemma l4h_M_reindex (r ε : ℝ) :
    Matrix.reindex l4h_equiv.symm l4h_equiv.symm
      (Matrix.fromBlocks (l4h_A r ε) (l4h_N r) (l4h_N r).conjTranspose (l4h_B r ε)) =
      Matrix.blockDiagonal (l4h_blocks r ε) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases i <;> fin_cases b <;> fin_cases j <;>
    simp [Matrix.reindex, Matrix.submatrix, l4h_equiv, Matrix.fromBlocks,
      l4h_A, l4h_B, l4h_N, Matrix.blockDiagonal, l4h_blocks]

private lemma l4h_charpoly_M {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    Matrix.charpoly
      (Matrix.fromBlocks (l4h_A r ε) (l4h_N r) (l4h_N r).conjTranspose (l4h_B r ε)) =
      ∏ k : Fin 6,
        (Polynomial.X -
          Polynomial.C (Complex.ofReal
            ((![l4h_L r ε + l4h_t r ε, l4h_L r ε + l4h_t r ε, 2 * r, 0, 0, 0] : Fin 6 → ℝ) k))) := by
  have hre := Matrix.charpoly_reindex l4h_equiv.symm
    (Matrix.fromBlocks (l4h_A r ε) (l4h_N r) (l4h_N r).conjTranspose (l4h_B r ε))
  rw [← hre, l4h_M_reindex]
  have hcharmat :
      Matrix.charmatrix (Matrix.blockDiagonal (l4h_blocks r ε)) =
        Matrix.blockDiagonal (fun k => Matrix.charmatrix (l4h_blocks r ε k)) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    fin_cases a <;> fin_cases i <;> fin_cases b <;> fin_cases j <;>
      simp [Matrix.charmatrix, Matrix.blockDiagonal, l4h_blocks]
  rw [Matrix.charpoly, hcharmat, Matrix.det_blockDiagonal, Fin.prod_univ_three]
  have hLtC : (l4h_L r ε : ℂ) * (l4h_t r ε : ℂ) = (r : ℂ) ^ 2 := by
    exact_mod_cast l4h_L_mul_t hr hε
  have hd0 : (Matrix.charmatrix (l4h_blocks r ε 0)).det =
      Polynomial.X * (Polynomial.X - Polynomial.C ((l4h_L r ε + l4h_t r ε : ℝ) : ℂ)) := by
    rw [Matrix.det_fin_two]
    simp [Matrix.charmatrix, l4h_blocks, map_add]
    have hC : Polynomial.C (l4h_L r ε : ℂ) * Polynomial.C (l4h_t r ε : ℂ) =
        Polynomial.C (r : ℂ) * Polynomial.C (r : ℂ) := by
      rw [← map_mul, ← map_mul, hLtC, sq]
    linear_combination hC
  have hd1 : (Matrix.charmatrix (l4h_blocks r ε 1)).det =
      Polynomial.X * (Polynomial.X - Polynomial.C ((2 * r : ℝ) : ℂ)) := by
    rw [Matrix.det_fin_two]
    simp [Matrix.charmatrix, l4h_blocks, map_mul, map_ofNat]
    ring
  have hd2 : (Matrix.charmatrix (l4h_blocks r ε 2)).det =
      Polynomial.X * (Polynomial.X - Polynomial.C ((l4h_L r ε + l4h_t r ε : ℝ) : ℂ)) := by
    rw [Matrix.det_fin_two]
    simp [Matrix.charmatrix, l4h_blocks, map_add]
    have hC : Polynomial.C (l4h_t r ε : ℂ) * Polynomial.C (l4h_L r ε : ℂ) =
        Polynomial.C (r : ℂ) * Polynomial.C (r : ℂ) := by
      rw [← map_mul, ← map_mul, mul_comm, hLtC, sq]
    linear_combination hC
  rw [hd0, hd1, hd2, Fin.prod_univ_six]
  simp
  ring

private lemma l4h_charpoly_sum (r ε : ℝ) :
    Matrix.charpoly (l4h_A r ε + l4h_B r ε) =
      ∏ k : Fin 3,
        (Polynomial.X -
          Polynomial.C (Complex.ofReal
            ((![2 * l4h_L r ε, r + l4h_t r ε, r + l4h_t r ε] : Fin 3 → ℝ) k))) := by
  rw [Matrix.charpoly, Matrix.det_fin_three, Fin.prod_univ_three]
  simp [Matrix.charmatrix, l4h_A, l4h_B, map_add, map_mul, map_ofNat]
  ring

theorem wishpool_solution : wishpool_target_prop := by
  intro r ε hr hε
  refine ⟨3, by omega, l4h_A r ε, l4h_N r, l4h_B r ε, 0, ⟨1, by omega⟩, ?_⟩
  refine ⟨l4h_M_posSemidef hr hε, l4h_N_normal r, l4h_N_roots_bound hr, ?_⟩
  let fullE : Fin 6 → ℝ := ![l4h_L r ε + l4h_t r ε, l4h_L r ε + l4h_t r ε, 2 * r, 0, 0, 0]
  let sumE : Fin 3 → ℝ := ![2 * l4h_L r ε, r + l4h_t r ε, r + l4h_t r ε]
  refine ⟨fullE, sumE, ⟨2, by omega⟩, rfl, ?_, ?_, l4h_charpoly_M hr hε, l4h_charpoly_sum r ε, ?_⟩
  · have hL : 0 < l4h_L r ε := l4h_L_pos hr hε
    have hLt : l4h_L r ε * l4h_t r ε = r ^ 2 := l4h_L_mul_t hr hε
    have hge : 2 * r ≤ l4h_L r ε + l4h_t r ε := by
      have hsq : 0 ≤ (l4h_L r ε - r) ^ 2 := sq_nonneg _
      nlinarith
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [fullE] at hab ⊢ <;> linarith
  · have hL_gt_r : r < l4h_L r ε := by
      unfold l4h_L
      have : 0 < r ^ 2 / ε := by positivity
      linarith
    have hL : 0 < l4h_L r ε := l4h_L_pos hr hε
    have ht_lt_r : l4h_t r ε < r := by
      unfold l4h_t
      rw [div_lt_iff₀ hL]
      nlinarith
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [sumE] at hab ⊢ <;> linarith
  · have hL : 0 < l4h_L r ε := l4h_L_pos hr hε
    have hL_gt : r ^ 2 / ε < l4h_L r ε := by
      unfold l4h_L
      linarith
    have ht_lt_ε : l4h_t r ε < ε := by
      unfold l4h_t
      rw [div_lt_iff₀ hL]
      have h1 : r ^ 2 < l4h_L r ε * ε := by
        have := (div_lt_iff₀ hε).mp hL_gt
        linarith
      linarith
    simp [fullE, sumE]
    linarith
