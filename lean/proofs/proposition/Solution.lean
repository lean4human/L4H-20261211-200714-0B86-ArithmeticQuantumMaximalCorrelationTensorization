import Mathlib
import Target

private noncomputable def rho0Mat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i = (0, 0) ∧ j = (0, 0) then (16 / 19 : ℂ)
    else if i = (0, 0) ∧ j = (1, 1) then (4 / 19 : ℂ)
    else if i = (1, 1) ∧ j = (0, 0) then (4 / 19 : ℂ)
    else if i = (0, 1) ∧ j = (0, 1) then (1 / 19 : ℂ)
    else if i = (1, 0) ∧ j = (1, 0) then (1 / 19 : ℂ)
    else if i = (1, 1) ∧ j = (1, 1) then (1 / 19 : ℂ)
    else 0

private lemma rho0Mat_posSemidef :
    @Matrix.PosSemidef (Fin 2 × Fin 2) ℂ _ Complex.partialOrder _ rho0Mat := by
  let : PartialOrder ℂ := Complex.partialOrder
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext ⟨i1, i2⟩ ⟨j1, j2⟩
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      simp [rho0Mat, Matrix.conjTranspose_apply]
  · intro x
    rw [Complex.le_def]
    constructor
    · simp [dotProduct, Matrix.mulVec, rho0Mat, Fintype.sum_prod_type, Fin.sum_univ_two]
      nlinarith [sq_nonneg (4 * (x (0, 0)).re + (x (1, 1)).re),
        sq_nonneg (4 * (x (0, 0)).im + (x (1, 1)).im),
        sq_nonneg (x (0, 1)).re, sq_nonneg (x (0, 1)).im,
        sq_nonneg (x (1, 0)).re, sq_nonneg (x (1, 0)).im]
    · simp [dotProduct, Matrix.mulVec, rho0Mat, Fintype.sum_prod_type, Fin.sum_univ_two]
      ring

private lemma rho0Mat_trace : rho0Mat.trace = 1 := by
  simp [rho0Mat, Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

private noncomputable def margDiag2 : Fin 2 → ℝ
  | 0 => 17 / 19
  | 1 => 2 / 19

private lemma margA_rho0Mat :
    (Matrix.of fun i j : Fin 2 =>
      Finset.univ.sum (fun k : Fin 2 => rho0Mat (i, k) (j, k))) =
    Matrix.diagonal (fun i : Fin 2 => (margDiag2 i : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rho0Mat, margDiag2, Fin.sum_univ_two] <;>
    norm_num

private lemma margB_rho0Mat :
    (Matrix.of fun k l : Fin 2 =>
      Finset.univ.sum (fun i : Fin 2 => rho0Mat (i, k) (i, l))) =
    Matrix.diagonal (fun i : Fin 2 => (margDiag2 i : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rho0Mat, margDiag2, Fin.sum_univ_two] <;>
    norm_num

private lemma herm_fin2_props {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) :
    (X 0 0).im = 0 ∧ (X 1 1).im = 0 ∧ X 1 0 = starRingEnd ℂ (X 0 1) := by
  have h00 : starRingEnd ℂ (X 0 0) = X 0 0 := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hX 0) 0
  have h11 : starRingEnd ℂ (X 1 1) = X 1 1 := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hX 1) 1
  have h10 : starRingEnd ℂ (X 0 1) = X 1 0 := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hX 1) 0
  refine ⟨?_, ?_, h10.symm⟩
  · have := congr_arg Complex.im h00
    simp at this
    linarith
  · have := congr_arg Complex.im h11
    simp at this
    linarith

private lemma single_copy_constraint {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X.IsHermitian)
    (ht : (Matrix.diagonal (fun i : Fin 2 => (margDiag2 i : ℂ)) * X).trace = 0)
    (hq : (Matrix.conjTranspose X *
      ((1 / 2 : ℂ) • (Matrix.diagonal (fun i : Fin 2 => (margDiag2 i : ℂ)) * X +
        X * Matrix.diagonal (fun i : Fin 2 => (margDiag2 i : ℂ))))).trace = 1) :
    (X 1 1).re = -(17 / 2 : ℝ) * (X 0 0).re ∧
      (17 / 2 : ℝ) * (X 0 0).re ^ 2 + (X 0 1).re ^ 2 + (X 0 1).im ^ 2 = 1 := by
  obtain ⟨h00, h11, h10⟩ := herm_fin2_props hX
  have ht_re := congr_arg Complex.re ht
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, margDiag2] at ht_re
  have hx1 : (X 1 1).re = -(17 / 2 : ℝ) * (X 0 0).re := by linarith
  have hq_re := congr_arg Complex.re hq
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, margDiag2, h10, h00, h11] at hq_re
  refine ⟨hx1, ?_⟩
  rw [hx1] at hq_re
  nlinarith

private lemma single_copy_bound {X Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (htX : (Matrix.diagonal (fun i : Fin 2 => (margDiag2 i : ℂ)) * X).trace = 0)
    (htY : (Matrix.diagonal (fun i : Fin 2 => (margDiag2 i : ℂ)) * Y).trace = 0)
    (hqX : (Matrix.conjTranspose X *
      ((1 / 2 : ℂ) • (Matrix.diagonal (fun i : Fin 2 => (margDiag2 i : ℂ)) * X +
        X * Matrix.diagonal (fun i : Fin 2 => (margDiag2 i : ℂ))))).trace = 1)
    (hqY : (Matrix.conjTranspose Y *
      ((1 / 2 : ℂ) • (Matrix.diagonal (fun i : Fin 2 => (margDiag2 i : ℂ)) * Y +
        Y * Matrix.diagonal (fun i : Fin 2 => (margDiag2 i : ℂ))))).trace = 1) :
    ‖(Matrix.kroneckerMap (· * ·) X (Matrix.conjTranspose Y) * rho0Mat).trace‖ ≤ 15 / 34 := by
  obtain ⟨hx00, hx11, hx10⟩ := herm_fin2_props hX
  obtain ⟨hy00, hy11, hy10⟩ := herm_fin2_props hY
  obtain ⟨hx1, hxnorm⟩ := single_copy_constraint hX htX hqX
  obtain ⟨hy1, hynorm⟩ := single_copy_constraint hY htY hqY
  set z : ℂ := (Matrix.kroneckerMap (· * ·) X (Matrix.conjTranspose Y) * rho0Mat).trace
  have hz_im : z.im = 0 := by
    simp [z, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two, rho0Mat,
      hx00, hx11, hx10, hy00, hy11, hy10]
    ring
  have hz_re : z.re =
      (15 / 4 : ℝ) * (X 0 0).re * (Y 0 0).re +
      (8 / 19 : ℝ) * ((X 0 1).re * (Y 0 1).re - (X 0 1).im * (Y 0 1).im) := by
    simp [z, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two, rho0Mat,
      hx00, hx11, hx10, hy00, hy11, hy10]
    rw [hx1, hy1]
    ring
  have hnorm_eq : ‖z‖ = |z.re| := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hz_im]
    simp [Real.sqrt_sq_eq_abs]
  rw [hnorm_eq, abs_le, hz_re]
  constructor
  · nlinarith [sq_nonneg ((X 0 0).re + (Y 0 0).re),
      sq_nonneg ((X 0 1).re + (Y 0 1).re),
      sq_nonneg ((X 0 1).im - (Y 0 1).im)]
  · nlinarith [sq_nonneg ((X 0 0).re - (Y 0 0).re),
      sq_nonneg ((X 0 1).re - (Y 0 1).re),
      sq_nonneg ((X 0 1).im + (Y 0 1).im)]

private noncomputable def jointMat :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  Matrix.of fun i j =>
    rho0Mat (i.1.1, i.2.1) (j.1.1, j.2.1) * rho0Mat (i.1.2, i.2.2) (j.1.2, j.2.2)

private noncomputable def margDiag4 (i : Fin 2 × Fin 2) : ℝ :=
  margDiag2 i.1 * margDiag2 i.2

private lemma margA_jointMat :
    (Matrix.of fun i j : Fin 2 × Fin 2 =>
      Finset.univ.sum (fun k : Fin 2 × Fin 2 => jointMat (i, k) (j, k))) =
    Matrix.diagonal (fun i : Fin 2 × Fin 2 => (margDiag4 i : ℂ)) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [jointMat, rho0Mat, margDiag4, margDiag2, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    norm_num

private lemma margB_jointMat :
    (Matrix.of fun k l : Fin 2 × Fin 2 =>
      Finset.univ.sum (fun i : Fin 2 × Fin 2 => jointMat (i, k) (i, l))) =
    Matrix.diagonal (fun i : Fin 2 × Fin 2 => (margDiag4 i : ℂ)) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [jointMat, rho0Mat, margDiag4, margDiag2, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    norm_num

private lemma margDiag4_ge (i : Fin 2 × Fin 2) : (4 / 361 : ℝ) ≤ margDiag4 i := by
  rcases i with ⟨i1, i2⟩
  fin_cases i1 <;> fin_cases i2 <;> simp [margDiag4, margDiag2] <;> norm_num

private lemma diag_quad_form_re {n : Type} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (X : Matrix n n ℂ) :
    ((Matrix.conjTranspose X *
      ((1 / 2 : ℂ) • (Matrix.diagonal (fun i => (d i : ℂ)) * X +
        X * Matrix.diagonal (fun i => (d i : ℂ))))).trace).re =
    Finset.univ.sum fun i => Finset.univ.sum fun j =>
      ((d j + d i) / 2) * (‖X j i‖ ^ 2) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.conjTranspose_apply, smul_eq_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hmul : star (X j i) * X j i = ((‖X j i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hstep :
      star (X j i) * ((1 / 2 : ℂ) * ((d j : ℂ) * X j i + X j i * (d i : ℂ))) =
      (((d j + d i) / 2 * ‖X j i‖ ^ 2 : ℝ) : ℂ) := by
    have h1 :
        star (X j i) * ((1 / 2 : ℂ) * ((d j : ℂ) * X j i + X j i * (d i : ℂ))) =
        ((1 / 2 : ℂ) * ((d j : ℂ) + (d i : ℂ))) * (star (X j i) * X j i) := by ring
    rw [h1, hmul]
    push_cast
    ring
  rw [hstep, Complex.ofReal_re]

private lemma entry_norm_bound {X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hq : (Matrix.conjTranspose X *
      ((1 / 2 : ℂ) • (Matrix.diagonal (fun i : Fin 2 × Fin 2 => (margDiag4 i : ℂ)) * X +
        X * Matrix.diagonal (fun i : Fin 2 × Fin 2 => (margDiag4 i : ℂ))))).trace = 1)
    (a b : Fin 2 × Fin 2) : ‖X a b‖ ≤ 10 := by
  have hsum :
      Finset.univ.sum (fun i : Fin 2 × Fin 2 => Finset.univ.sum (fun j : Fin 2 × Fin 2 =>
        ((margDiag4 j + margDiag4 i) / 2) * (‖X j i‖ ^ 2))) = 1 := by
    rw [← diag_quad_form_re, hq]
    simp
  have hterm_nonneg : ∀ i j : Fin 2 × Fin 2,
      0 ≤ ((margDiag4 j + margDiag4 i) / 2) * (‖X j i‖ ^ 2) := by
    intro i j
    have hi := margDiag4_ge i
    have hj := margDiag4_ge j
    positivity
  have hle1 : ((margDiag4 a + margDiag4 b) / 2) * (‖X a b‖ ^ 2) ≤ 1 := by
    rw [← hsum]
    have hinner : ((margDiag4 a + margDiag4 b) / 2) * (‖X a b‖ ^ 2) ≤
        Finset.univ.sum (fun j : Fin 2 × Fin 2 =>
          ((margDiag4 j + margDiag4 b) / 2) * (‖X j b‖ ^ 2)) :=
      Finset.single_le_sum (fun j _ => hterm_nonneg b j) (Finset.mem_univ a)
    have houter :
        Finset.univ.sum (fun j : Fin 2 × Fin 2 =>
          ((margDiag4 j + margDiag4 b) / 2) * (‖X j b‖ ^ 2)) ≤
        Finset.univ.sum (fun i : Fin 2 × Fin 2 =>
          Finset.univ.sum (fun j : Fin 2 × Fin 2 =>
            ((margDiag4 j + margDiag4 i) / 2) * (‖X j i‖ ^ 2))) :=
      Finset.single_le_sum
        (fun i _ => Finset.sum_nonneg (fun j _ => hterm_nonneg i j)) (Finset.mem_univ b)
    exact le_trans hinner houter
  have hda := margDiag4_ge a
  have hdb := margDiag4_ge b
  have hsq : ‖X a b‖ ^ 2 ≤ 100 := by nlinarith [sq_nonneg ‖X a b‖]
  nlinarith [norm_nonneg (X a b)]

private lemma rho0Mat_entry_norm_le (i j : Fin 2 × Fin 2) : ‖rho0Mat i j‖ ≤ 1 := by
  rcases i with ⟨i1, i2⟩
  rcases j with ⟨j1, j2⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [rho0Mat] <;> norm_num

private lemma jointMat_entry_norm_le
    (i j : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : ‖jointMat i j‖ ≤ 1 := by
  simp only [jointMat, Matrix.of_apply, norm_mul]
  have h1 := rho0Mat_entry_norm_le (i.1.1, i.2.1) (j.1.1, j.2.1)
  have h2 := rho0Mat_entry_norm_le (i.1.2, i.2.2) (j.1.2, j.2.2)
  have h1n : 0 ≤ ‖rho0Mat (i.1.1, i.2.1) (j.1.1, j.2.1)‖ := norm_nonneg _
  have h2n : 0 ≤ ‖rho0Mat (i.1.2, i.2.2) (j.1.2, j.2.2)‖ := norm_nonneg _
  nlinarith

private lemma joint_trace_norm_le {X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hqX : (Matrix.conjTranspose X *
      ((1 / 2 : ℂ) • (Matrix.diagonal (fun i : Fin 2 × Fin 2 => (margDiag4 i : ℂ)) * X +
        X * Matrix.diagonal (fun i : Fin 2 × Fin 2 => (margDiag4 i : ℂ))))).trace = 1)
    (hqY : (Matrix.conjTranspose Y *
      ((1 / 2 : ℂ) • (Matrix.diagonal (fun i : Fin 2 × Fin 2 => (margDiag4 i : ℂ)) * Y +
        Y * Matrix.diagonal (fun i : Fin 2 × Fin 2 => (margDiag4 i : ℂ))))).trace = 1) :
    ‖(Matrix.kroneckerMap (· * ·) X (Matrix.conjTranspose Y) * jointMat).trace‖ ≤ 25600 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  calc
    ‖Finset.univ.sum fun i => Finset.univ.sum fun j =>
        Matrix.kroneckerMap (· * ·) X (Matrix.conjTranspose Y) i j * jointMat j i‖
      ≤ Finset.univ.sum fun i => ‖Finset.univ.sum fun j =>
          Matrix.kroneckerMap (· * ·) X (Matrix.conjTranspose Y) i j * jointMat j i‖ :=
        norm_sum_le _ _
    _ ≤ Finset.univ.sum fun i => Finset.univ.sum fun j =>
          ‖Matrix.kroneckerMap (· * ·) X (Matrix.conjTranspose Y) i j * jointMat j i‖ :=
        Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ Finset.univ.sum fun _ : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
          Finset.univ.sum fun _ : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) => (100 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        simp only [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, norm_mul,
          Complex.star_def, RCLike.norm_conj]
        have hx := entry_norm_bound hqX i.1 j.1
        have hy := entry_norm_bound hqY j.2 i.2
        have hj := jointMat_entry_norm_le j i
        have hxn : 0 ≤ ‖X i.1 j.1‖ := norm_nonneg _
        have hyn : 0 ≤ ‖Y j.2 i.2‖ := norm_nonneg _
        have hjn : 0 ≤ ‖jointMat j i‖ := norm_nonneg _
        have hxy : ‖X i.1 j.1‖ * ‖Y j.2 i.2‖ ≤ 100 := by nlinarith
        nlinarith
    _ = 25600 := by
        simp [Finset.sum_const, Fintype.card_prod]
        norm_num

private noncomputable def witnessX : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun i j =>
    if (i = (0, 1) ∧ j = (1, 0)) ∨ (i = (1, 0) ∧ j = (0, 1)) then
      ((19 / Real.sqrt 68 : ℝ) : ℂ)
    else 0

private lemma witnessX_isHermitian : witnessX.IsHermitian := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [witnessX, Matrix.conjTranspose_apply]

private lemma witnessX_trace_zero :
    (Matrix.diagonal (fun i : Fin 2 × Fin 2 => (margDiag4 i : ℂ)) * witnessX).trace = 0 := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, witnessX,
    Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma witnessX_quad_one :
    (Matrix.conjTranspose witnessX *
      ((1 / 2 : ℂ) • (Matrix.diagonal (fun i : Fin 2 × Fin 2 => (margDiag4 i : ℂ)) * witnessX +
        witnessX * Matrix.diagonal (fun i : Fin 2 × Fin 2 => (margDiag4 i : ℂ))))).trace = 1 := by
  have hsq : (Real.sqrt 68 : ℝ) ^ 2 = 68 := Real.sq_sqrt (by norm_num)
  have hsqc : ((Real.sqrt 68 : ℝ) : ℂ) ^ 2 = 68 := by exact_mod_cast hsq
  have hne : ((Real.sqrt 68 : ℝ) : ℂ) ≠ 0 := by
    have : Real.sqrt 68 ≠ 0 := by positivity
    exact_mod_cast this
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    witnessX, margDiag4, margDiag2, Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]
  field_simp [hne]
  rw [hsqc]
  norm_num

private lemma witnessX_obj :
    ‖(Matrix.kroneckerMap (· * ·) witnessX (Matrix.conjTranspose witnessX) * jointMat).trace‖ =
      8 / 17 := by
  have hsq : (Real.sqrt 68 : ℝ) ^ 2 = 68 := Real.sq_sqrt (by norm_num)
  have hsqc : ((Real.sqrt 68 : ℝ) : ℂ) ^ 2 = 68 := by exact_mod_cast hsq
  have hne : ((Real.sqrt 68 : ℝ) : ℂ) ≠ 0 := by
    have : Real.sqrt 68 ≠ 0 := by positivity
    exact_mod_cast this
  have htr :
      (Matrix.kroneckerMap (· * ·) witnessX (Matrix.conjTranspose witnessX) * jointMat).trace =
        (8 / 17 : ℂ) := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.conjTranspose_apply, witnessX, jointMat, rho0Mat,
      Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]
    field_simp [hne]
    rw [hsqc]
    norm_num
  rw [htr]
  norm_num

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨2, 2, 2, 2, rho0Mat, rho0Mat, rho0Mat_posSemidef, rho0Mat_trace,
    rho0Mat_posSemidef, rho0Mat_trace, ?_⟩
  dsimp only
  rw [max_self]
  have h_upper :
      sSup {r : ℝ | ∃ (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 2) (Fin 2) ℂ),
        X.IsHermitian ∧ Y.IsHermitian ∧
        ((Matrix.of fun i j => Finset.univ.sum (fun k : Fin 2 => rho0Mat (i, k) (j, k))) * X).trace = 0 ∧
        ((Matrix.of fun k l => Finset.univ.sum (fun i : Fin 2 => rho0Mat (i, k) (i, l))) * Y).trace = 0 ∧
        (Matrix.conjTranspose X * ((1 / 2 : ℂ) • ((Matrix.of fun i j => Finset.univ.sum (fun k : Fin 2 => rho0Mat (i, k) (j, k))) * X + X * (Matrix.of fun i j => Finset.univ.sum (fun k : Fin 2 => rho0Mat (i, k) (j, k)))))).trace = 1 ∧
        (Matrix.conjTranspose Y * ((1 / 2 : ℂ) • ((Matrix.of fun k l => Finset.univ.sum (fun i : Fin 2 => rho0Mat (i, k) (i, l))) * Y + Y * (Matrix.of fun k l => Finset.univ.sum (fun i : Fin 2 => rho0Mat (i, k) (i, l)))))).trace = 1 ∧
        r = ‖(Matrix.kroneckerMap (· * ·) X (Matrix.conjTranspose Y) * rho0Mat).trace‖} ≤ 15 / 34 := by
    apply Real.sSup_le
    · rintro r ⟨X, Y, hX, hY, htX, htY, hqX, hqY, rfl⟩
      rw [margA_rho0Mat] at htX hqX
      rw [margB_rho0Mat] at htY hqY
      exact single_copy_bound hX hY htX htY hqX hqY
    · norm_num
  have h_bdd :
      BddAbove {r : ℝ | ∃ (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
          (Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        X.IsHermitian ∧ Y.IsHermitian ∧
        ((Matrix.of fun i j => Finset.univ.sum (fun k : Fin 2 × Fin 2 => jointMat (i, k) (j, k))) * X).trace = 0 ∧
        ((Matrix.of fun k l => Finset.univ.sum (fun i : Fin 2 × Fin 2 => jointMat (i, k) (i, l))) * Y).trace = 0 ∧
        (Matrix.conjTranspose X * ((1 / 2 : ℂ) • ((Matrix.of fun i j => Finset.univ.sum (fun k : Fin 2 × Fin 2 => jointMat (i, k) (j, k))) * X + X * (Matrix.of fun i j => Finset.univ.sum (fun k : Fin 2 × Fin 2 => jointMat (i, k) (j, k)))))).trace = 1 ∧
        (Matrix.conjTranspose Y * ((1 / 2 : ℂ) • ((Matrix.of fun k l => Finset.univ.sum (fun i : Fin 2 × Fin 2 => jointMat (i, k) (i, l))) * Y + Y * (Matrix.of fun k l => Finset.univ.sum (fun i : Fin 2 × Fin 2 => jointMat (i, k) (i, l)))))).trace = 1 ∧
        r = ‖(Matrix.kroneckerMap (· * ·) X (Matrix.conjTranspose Y) * jointMat).trace‖} := by
    refine ⟨25600, ?_⟩
    rintro r ⟨X, Y, _, _, _, _, hqX, hqY, rfl⟩
    rw [margA_jointMat] at hqX
    rw [margB_jointMat] at hqY
    exact joint_trace_norm_le hqX hqY
  have h_mem :
      (8 / 17 : ℝ) ∈ {r : ℝ | ∃ (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
          (Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        X.IsHermitian ∧ Y.IsHermitian ∧
        ((Matrix.of fun i j => Finset.univ.sum (fun k : Fin 2 × Fin 2 => jointMat (i, k) (j, k))) * X).trace = 0 ∧
        ((Matrix.of fun k l => Finset.univ.sum (fun i : Fin 2 × Fin 2 => jointMat (i, k) (i, l))) * Y).trace = 0 ∧
        (Matrix.conjTranspose X * ((1 / 2 : ℂ) • ((Matrix.of fun i j => Finset.univ.sum (fun k : Fin 2 × Fin 2 => jointMat (i, k) (j, k))) * X + X * (Matrix.of fun i j => Finset.univ.sum (fun k : Fin 2 × Fin 2 => jointMat (i, k) (j, k)))))).trace = 1 ∧
        (Matrix.conjTranspose Y * ((1 / 2 : ℂ) • ((Matrix.of fun k l => Finset.univ.sum (fun i : Fin 2 × Fin 2 => jointMat (i, k) (i, l))) * Y + Y * (Matrix.of fun k l => Finset.univ.sum (fun i : Fin 2 × Fin 2 => jointMat (i, k) (i, l)))))).trace = 1 ∧
        r = ‖(Matrix.kroneckerMap (· * ·) X (Matrix.conjTranspose Y) * jointMat).trace‖} := by
    refine ⟨witnessX, witnessX, witnessX_isHermitian, witnessX_isHermitian, ?_, ?_, ?_, ?_, ?_⟩
    · rw [margA_jointMat]; exact witnessX_trace_zero
    · rw [margB_jointMat]; exact witnessX_trace_zero
    · rw [margA_jointMat]; exact witnessX_quad_one
    · rw [margB_jointMat]; exact witnessX_quad_one
    · exact witnessX_obj.symm
  have h_lower :
      (8 / 17 : ℝ) ≤
      sSup {r : ℝ | ∃ (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
          (Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        X.IsHermitian ∧ Y.IsHermitian ∧
        ((Matrix.of fun i j => Finset.univ.sum (fun k : Fin 2 × Fin 2 => jointMat (i, k) (j, k))) * X).trace = 0 ∧
        ((Matrix.of fun k l => Finset.univ.sum (fun i : Fin 2 × Fin 2 => jointMat (i, k) (i, l))) * Y).trace = 0 ∧
        (Matrix.conjTranspose X * ((1 / 2 : ℂ) • ((Matrix.of fun i j => Finset.univ.sum (fun k : Fin 2 × Fin 2 => jointMat (i, k) (j, k))) * X + X * (Matrix.of fun i j => Finset.univ.sum (fun k : Fin 2 × Fin 2 => jointMat (i, k) (j, k)))))).trace = 1 ∧
        (Matrix.conjTranspose Y * ((1 / 2 : ℂ) • ((Matrix.of fun k l => Finset.univ.sum (fun i : Fin 2 × Fin 2 => jointMat (i, k) (i, l))) * Y + Y * (Matrix.of fun k l => Finset.univ.sum (fun i : Fin 2 × Fin 2 => jointMat (i, k) (i, l)))))).trace = 1 ∧
        r = ‖(Matrix.kroneckerMap (· * ·) X (Matrix.conjTranspose Y) * jointMat).trace‖} :=
    le_csSup h_bdd h_mem
  change sSup {r : ℝ | ∃ (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
          (Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        X.IsHermitian ∧ Y.IsHermitian ∧
        ((Matrix.of fun i j => Finset.univ.sum (fun k : Fin 2 × Fin 2 => jointMat (i, k) (j, k))) * X).trace = 0 ∧
        ((Matrix.of fun k l => Finset.univ.sum (fun i : Fin 2 × Fin 2 => jointMat (i, k) (i, l))) * Y).trace = 0 ∧
        (Matrix.conjTranspose X * ((1 / 2 : ℂ) • ((Matrix.of fun i j => Finset.univ.sum (fun k : Fin 2 × Fin 2 => jointMat (i, k) (j, k))) * X + X * (Matrix.of fun i j => Finset.univ.sum (fun k : Fin 2 × Fin 2 => jointMat (i, k) (j, k)))))).trace = 1 ∧
        (Matrix.conjTranspose Y * ((1 / 2 : ℂ) • ((Matrix.of fun k l => Finset.univ.sum (fun i : Fin 2 × Fin 2 => jointMat (i, k) (i, l))) * Y + Y * (Matrix.of fun k l => Finset.univ.sum (fun i : Fin 2 × Fin 2 => jointMat (i, k) (i, l)))))).trace = 1 ∧
        r = ‖(Matrix.kroneckerMap (· * ·) X (Matrix.conjTranspose Y) * jointMat).trace‖} ≠ _
  linarith
