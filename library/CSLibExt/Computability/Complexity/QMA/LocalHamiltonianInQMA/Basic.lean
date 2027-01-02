/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.LocalHamiltonianInQMA.Energy

/-!
# The 2-local Hamiltonian problem has a QMA verifier

For an input of length $n$, the verifier of
`CSLibExt.Computability.Complexity.QMA.LocalHamiltonianInQMA.Verifier` accepts

* some unit witness with probability at least $c(n) = \frac12 + \frac{1}{16 (17 n + 3)(n + 1)}$
  on every yes-instance of the 2-local Hamiltonian problem (`lhGates_complete`), and
* every unit witness with probability at most $s(n) = \frac12 - \frac{1}{16 (17 n + 3)(n + 1)}$
  on every no-instance (`lhGates_sound`).

The thresholds are rational, depend only on $n$, lie in $[0, 1]$, and are separated by
$1 / (8 (17 n + 3)(n + 1))$. The proof: the witness register holds a state of the Hamiltonian $H$
of the terms relabeled to their touched qubits, which has the ground energy of the instance; the
acceptance probability is $\frac12 - \frac{1}{2^K 2^R} S$ with
$S \approx \frac{2^R}{2} (\langle \psi | H | \psi \rangle - \mu)$ (`acceptProb_lhCircuit`); and
the clamped midpoint $\mu$ lies at least $1 / (2 (n + 1))$ above the ground energy of a
yes-instance and below every energy of a no-instance, while the rounding error is at most a
quarter of that margin.

Together with the gate bound and well-formedness of the verifier this gives every condition of
`QMAPromiseWith` except polynomial-time generation of the gates, which is the hypothesis of
`localHam_qmaPromiseWith` (`LHGatesPolyTime`).

Sources: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4; J. Kempe, A. Y. Kitaev and O. Regev, The complexity of
the local Hamiltonian problem, SIAM Journal on Computing 35 (2006), 1070-1097, Section 1.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.LocalHamiltonian

set_option autoImplicit false

open scoped Matrix ComplexOrder
open Cslib.Complexity.Classes MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

/-! ### Thresholds -/

/-- **Completeness threshold.** $c(n) = \frac12 + \frac{1}{16 (17 n + 3)(n + 1)}$. -/
def lhCompleteness (n : ℕ) : ℚ := 1 / 2 + 1 / (16 * labelBound n * (n + 1))

/-- **Soundness threshold.** $s(n) = \frac12 - \frac{1}{16 (17 n + 3)(n + 1)}$. -/
def lhSoundness (n : ℕ) : ℚ := 1 / 2 - 1 / (16 * labelBound n * (n + 1))

theorem ratCast_lhCompleteness (n : ℕ) :
    ((lhCompleteness n : ℚ) : ℝ) = 1 / 2 + 1 / (16 * (17 * n + 3) * (n + 1)) := by
  unfold lhCompleteness labelBound
  push_cast
  ring

theorem ratCast_lhSoundness (n : ℕ) :
    ((lhSoundness n : ℚ) : ℝ) = 1 / 2 - 1 / (16 * (17 * n + 3) * (n + 1)) := by
  unfold lhSoundness labelBound
  push_cast
  ring

/-- **The gap polynomial is positive.** -/
theorem gapPoly_pos (n : ℕ) : 0 < gapPoly.eval n := by
  rw [gapPoly_eval]
  unfold labelBound
  positivity

/-- **The thresholds are separated by the inverse gap polynomial.**
$c(n) - s(n) = 1 / (8 (17 n + 3)(n + 1))$. -/
theorem lhCompleteness_sub_lhSoundness (n : ℕ) :
    ((lhCompleteness n : ℚ) : ℝ) - ((lhSoundness n : ℚ) : ℝ) = 1 / ((gapPoly.eval n : ℕ) : ℝ) := by
  rw [ratCast_lhCompleteness, ratCast_lhSoundness, gapPoly_eval]
  unfold labelBound
  push_cast
  field_simp
  ring

/-- **The completeness threshold is a probability.** -/
theorem lhCompleteness_mem_Icc (n : ℕ) : ((lhCompleteness n : ℚ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ratCast_lhCompleteness]
  have h : 1 / (16 * (17 * (n : ℝ) + 3) * (n + 1)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h0 : 0 ≤ 1 / (16 * (17 * (n : ℝ) + 3) * (n + 1)) := by positivity
  constructor <;> linarith

/-- **The soundness threshold is a probability.** -/
theorem lhSoundness_mem_Icc (n : ℕ) : ((lhSoundness n : ℚ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ratCast_lhSoundness]
  have h : 1 / (16 * (17 * (n : ℝ) + 3) * (n + 1)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h0 : 0 ≤ 1 / (16 * (17 * (n : ℝ) + 3) * (n + 1)) := by positivity
  constructor <;> linarith

/-! ### Real arithmetic -/

-- The clamped midpoint lies at least `1 / (2 (n + 1))` above a yes-energy.
private theorem yes_margin {h a b T n : ℝ} (hh0 : 0 ≤ h) (hhT : h ≤ T) (hha : h ≤ a)
    (hgap : 1 / (T + 1) ≤ b - a) (hTn : T ≤ n) :
    1 / (2 * (n + 1)) ≤ max (-1) (min ((a + b) / 2) (T + 1)) - h := by
  have h1 : 1 / (n + 1) ≤ 1 / (T + 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have h2 : 1 / (2 * (n + 1)) = (1 / (n + 1)) / 2 := by field_simp
  have h3 : 1 / (n + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hγ : 1 / (2 * (n + 1)) ≤ min ((a + b) / 2) (T + 1) - h := by
    rw [le_sub_iff_add_le]
    refine le_min ?_ ?_ <;> linarith
  linarith [le_max_right (-1 : ℝ) (min ((a + b) / 2) (T + 1))]

-- The clamped midpoint lies at least `1 / (2 (n + 1))` below a no-energy.
private theorem no_margin {h a b T n : ℝ} (hh0 : 0 ≤ h) (hbh : b ≤ h)
    (hgap : 1 / (T + 1) ≤ b - a) (hTn : T ≤ n) (hT0 : 0 ≤ T) :
    1 / (2 * (n + 1)) ≤ h - max (-1) (min ((a + b) / 2) (T + 1)) := by
  have h1 : 1 / (n + 1) ≤ 1 / (T + 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have h2 : 1 / (2 * (n + 1)) = (1 / (n + 1)) / 2 := by field_simp
  have h3 : 1 / (n + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have : max (-1) (min ((a + b) / 2) (T + 1)) ≤ h - 1 / (2 * (n + 1)) := by
    refine max_le ?_ ((min_le_left _ _).trans ?_) <;> linarith
  linarith

-- A margin below the midpoint yields acceptance at least `c(n)`.
private theorem accept_lower {n : ℕ} {X Y S d T : ℝ} (hX0 : 0 < X) (hX : X ≤ 2 * (17 * n + 3))
    (hY : 4 * (n + 1) * (16 * n + 1) ≤ Y) (hT : T ≤ n)
    (hS : |S - Y / 2 * d| ≤ 8 * T + 1 / 2) (hd : d ≤ -(1 / (2 * (n + 1)))) :
    1 / 2 + 1 / (16 * (17 * n + 3) * (n + 1)) ≤ 1 / 2 - 1 / (X * Y) * S := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hq : 8 * n + 1 / 2 ≤ Y / (8 * (n + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hYd : Y / 2 * d ≤ -(2 * (Y / (8 * (n + 1)))) := by
    have := mul_le_mul_of_nonneg_left hd (le_of_lt (half_pos hY0))
    have e : Y / 2 * -(1 / (2 * (n + 1))) = -(2 * (Y / (8 * (n + 1)))) := by
      field_simp
      ring
    linarith
  have hS' : S ≤ -(Y / (8 * (n + 1))) := by
    have := (abs_le.mp hS).2
    linarith
  have h1 : 1 / (X * Y) * S ≤ 1 / (X * Y) * (-(Y / (8 * (n + 1)))) :=
    mul_le_mul_of_nonneg_left hS' (by positivity)
  have e2 : 1 / (X * Y) * (-(Y / (8 * (n + 1)))) = -(1 / (8 * X * (n + 1))) := by
    field_simp
  have h3 : 1 / (16 * (17 * n + 3) * (n + 1)) ≤ 1 / (8 * X * (n + 1)) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  linarith

-- A margin above the midpoint yields acceptance at most `s(n)`.
private theorem accept_upper {n : ℕ} {X Y S d T : ℝ} (hX0 : 0 < X) (hX : X ≤ 2 * (17 * n + 3))
    (hY : 4 * (n + 1) * (16 * n + 1) ≤ Y) (hT : T ≤ n)
    (hS : |S - Y / 2 * d| ≤ 8 * T + 1 / 2) (hd : 1 / (2 * (n + 1)) ≤ d) :
    1 / 2 - 1 / (X * Y) * S ≤ 1 / 2 - 1 / (16 * (17 * n + 3) * (n + 1)) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hq : 8 * n + 1 / 2 ≤ Y / (8 * (n + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hYd : 2 * (Y / (8 * (n + 1))) ≤ Y / 2 * d := by
    have := mul_le_mul_of_nonneg_left hd (le_of_lt (half_pos hY0))
    have e : Y / 2 * (1 / (2 * (n + 1))) = 2 * (Y / (8 * (n + 1))) := by
      field_simp
      ring
    linarith
  have hS' : Y / (8 * (n + 1)) ≤ S := by
    have := (abs_le.mp hS).1
    linarith
  have h1 : 1 / (X * Y) * (Y / (8 * (n + 1))) ≤ 1 / (X * Y) * S :=
    mul_le_mul_of_nonneg_left hS' (by positivity)
  have e2 : 1 / (X * Y) * (Y / (8 * (n + 1))) = 1 / (8 * X * (n + 1)) := by
    field_simp
  have h3 : 1 / (16 * (17 * n + 3) * (n + 1)) ≤ 1 / (8 * X * (n + 1)) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  linarith

/-! ### The relabeled Hamiltonian on the witness register -/

section Witness

variable {n₀ M : ℕ} {terms : List LocalTerm}

/-- **Relabeled terms are valid on the witness register.** -/
theorem localTermValid_relabel (hvalid : ∀ t ∈ terms, localTermValid n₀ t)
    (hM : 2 * terms.length ≤ M) :
    ∀ t ∈ terms.map (compressTerm (touchedQubits terms)), localTermValid M t := by
  intro t ht
  have hv := localTermValid_compressInstance hvalid t ht
  have hk := compressInstance_fst_le_two_mul terms
  exact ⟨hv.1, lt_of_lt_of_le hv.2.1 (hk.trans hM), hv.2.2⟩

/-- **The relabeled Hamiltonian has the ground energy of the instance.** -/
theorem groundEnergy_relabel (hvalid : ∀ t ∈ terms, localTermValid n₀ t)
    (hM : 2 * terms.length ≤ M) (hH : (hamiltonian n₀ terms).IsHermitian) :
    groundEnergy (hamiltonian M (terms.map (compressTerm (touchedQubits terms))))
        (hamiltonian_posSemidef (localTermValid_relabel hvalid hM)).isHermitian =
      groundEnergy (hamiltonian n₀ terms) hH := by
  have hk : (touchedQubits terms).length ≤ M :=
    (compressInstance_fst_le_two_mul terms).trans hM
  have h₂ : (hamiltonian (touchedQubits terms).length
      (terms.map (compressTerm (touchedQubits terms)))).IsHermitian :=
    (hamiltonian_posSemidef (localTermValid_compressInstance hvalid)).isHermitian
  have hf : ∀ t ∈ terms.map (compressTerm (touchedQubits terms)),
      ∃ a b : Fin (touchedQubits terms).length, t.1 = (Fin.castLE hk a).val ∧
        t.2.1 = (Fin.castLE hk b).val ∧ id t = (a.val, b.val, t.2.2) := by
    intro t ht
    have hv := localTermValid_compressInstance hvalid t ht
    exact ⟨⟨t.1, hv.1.trans hv.2.1⟩, ⟨t.2.1, hv.2.1⟩, rfl, rfl, rfl⟩
  have e1 := groundEnergy_hamiltonian_eq_of_support (Fin.castLE hk) (Fin.castLE_injective hk)
    (terms.map (compressTerm (touchedQubits terms))) id hf
    (hamiltonian_posSemidef (localTermValid_relabel hvalid hM)).isHermitian
    (by rw [List.map_id]; exact h₂)
  refine e1.trans ((groundEnergy_congr (congrArg _ (List.map_id _)) _ h₂).trans ?_)
  exact (groundEnergy_compressInstance hvalid hH h₂).symm

end Witness

/-! ### Completeness and soundness -/

/-- **Completeness.** On every yes-instance $x$ of the 2-local Hamiltonian problem, some unit
witness on $2|x| + 2$ qubits makes the verifier accept with probability at least $c(|x|)$. -/
theorem lhGates_complete (x : List Bool) (hx : x ∈ LocalHamYes) :
    ∃ ψ : Fin (2 ^ witnessPoly.eval x.length) → ℂ, sqNorm ψ = 1 ∧
      ((lhCompleteness x.length : ℚ) : ℝ) ≤ acceptProb
        (applyCircuit (x.length + witnessPoly.eval x.length + ancillaPoly.eval x.length)
          (lhGates x) (initState x (witnessPoly.eval x.length) (ancillaPoly.eval x.length) ψ)) := by
  obtain ⟨n₀, terms, a, b, hdec, hvalid, hgap, hH, hle⟩ := hx
  rw [lhGates_of_bitDecode hdec]
  have hT := length_le_of_bitDecode hdec
  generalize hM : witnessPoly.eval x.length = M
  generalize hA : ancillaPoly.eval x.length = A
  rw [witnessPoly_eval] at hM
  rw [ancillaPoly_eval] at hA
  have hM2 : 2 * terms.length ≤ M := by
    rw [← hM]
    unfold witnessCount
    omega
  have hvM := localTermValid_relabel hvalid hM2
  have hPSD := hamiltonian_posSemidef hvM
  obtain ⟨ψ, hψ1, hψE⟩ := exists_sqNorm_eq_one_re_star_dotProduct_eq hPSD.isHermitian
  refine ⟨ψ, hψ1, ?_⟩
  obtain ⟨S, hacc, hS⟩ := acceptProb_lhCircuit a b hvalid hT hM.symm hA.symm ψ hψ1
  rw [hacc, ratCast_lhCompleteness]
  set e := (star ψ ⬝ᵥ (hamiltonian M (terms.map (compressTerm (touchedQubits terms))) *ᵥ ψ)).re
  have he0 : 0 ≤ e := (Complex.nonneg_iff.mp (hPSD.dotProduct_mulVec_nonneg ψ)).1
  have heT : e ≤ terms.length := by
    have := re_star_dotProduct_hamiltonian_mulVec_le hvM ψ
    rw [hψ1, List.length_map, mul_one] at this
    exact this
  have hea : e ≤ ((toRat a : ℚ) : ℝ) := by
    rw [hψE, groundEnergy_relabel hvalid hM2 hH]
    exact hle
  have hgapR : 1 / ((terms.length : ℝ) + 1) ≤ ((toRat b : ℚ) : ℝ) - ((toRat a : ℚ) : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hgap
    push_cast at h
    exact h
  have hTn : (terms.length : ℝ) ≤ x.length := by exact_mod_cast hT
  have hμ : ((biasMid terms.length a b : ℚ) : ℝ) =
      max (-1) (min ((((toRat a : ℚ) : ℝ) + ((toRat b : ℚ) : ℝ)) / 2) (terms.length + 1)) := by
    unfold biasMid
    push_cast
    rfl
  have hd := yes_margin he0 heT hea hgapR hTn
  rw [← hμ] at hd
  refine accept_lower (n := x.length) (T := terms.length) (by positivity) ?_ ?_ hTn hS
    (by linarith)
  · have := two_pow_indexBits_le x.length
    unfold labelBound at this
    exact_mod_cast this
  · have := precision_le x.length
    exact_mod_cast this

/-- **Soundness.** On every no-instance $x$ of the 2-local Hamiltonian problem, every unit witness
on $2|x| + 2$ qubits makes the verifier accept with probability at most $s(|x|)$. -/
theorem lhGates_sound (x : List Bool) (hx : x ∈ LocalHamNo) :
    ∀ ψ : Fin (2 ^ witnessPoly.eval x.length) → ℂ, sqNorm ψ = 1 →
      acceptProb
        (applyCircuit (x.length + witnessPoly.eval x.length + ancillaPoly.eval x.length)
          (lhGates x) (initState x (witnessPoly.eval x.length) (ancillaPoly.eval x.length) ψ)) ≤
        ((lhSoundness x.length : ℚ) : ℝ) := by
  obtain ⟨n₀, terms, a, b, hdec, hvalid, hgap, hH, hge⟩ := hx
  rw [lhGates_of_bitDecode hdec]
  have hT := length_le_of_bitDecode hdec
  generalize hM : witnessPoly.eval x.length = M
  generalize hA : ancillaPoly.eval x.length = A
  rw [witnessPoly_eval] at hM
  rw [ancillaPoly_eval] at hA
  intro ψ hψ1
  have hM2 : 2 * terms.length ≤ M := by
    rw [← hM]
    unfold witnessCount
    omega
  have hvM := localTermValid_relabel hvalid hM2
  have hPSD := hamiltonian_posSemidef hvM
  obtain ⟨S, hacc, hS⟩ := acceptProb_lhCircuit a b hvalid hT hM.symm hA.symm ψ hψ1
  rw [hacc, ratCast_lhSoundness]
  set e := (star ψ ⬝ᵥ (hamiltonian M (terms.map (compressTerm (touchedQubits terms))) *ᵥ ψ)).re
  have he0 : 0 ≤ e := (Complex.nonneg_iff.mp (hPSD.dotProduct_mulVec_nonneg ψ)).1
  have hbe : ((toRat b : ℚ) : ℝ) ≤ e := by
    have h1 := groundEnergy_le_re_star_dotProduct hPSD.isHermitian hψ1
    rw [groundEnergy_relabel hvalid hM2 hH] at h1
    exact hge.trans h1
  have hgapR : 1 / ((terms.length : ℝ) + 1) ≤ ((toRat b : ℚ) : ℝ) - ((toRat a : ℚ) : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hgap
    push_cast at h
    exact h
  have hTn : (terms.length : ℝ) ≤ x.length := by exact_mod_cast hT
  have hT0 : (0 : ℝ) ≤ terms.length := by positivity
  have hμ : ((biasMid terms.length a b : ℚ) : ℝ) =
      max (-1) (min ((((toRat a : ℚ) : ℝ) + ((toRat b : ℚ) : ℝ)) / 2) (terms.length + 1)) := by
    unfold biasMid
    push_cast
    rfl
  have hd := no_margin he0 hbe hgapR hTn hT0
  rw [← hμ] at hd
  refine accept_upper (n := x.length) (T := terms.length) (by positivity) ?_ ?_ hTn hS hd
  · have := two_pow_indexBits_le x.length
    unfold labelBound at this
    exact_mod_cast this
  · have := precision_le x.length
    exact_mod_cast this

/-! ### The verifier family -/

/-- **Polynomial-time generation of the verifier.** The statement that the gate generator of the
verifier is polynomial-time computable: the one condition of the QMA promise that the membership
theorem below takes as a hypothesis. -/
def LHGatesPolyTime : Prop := IsPolyTime lhGates

/-- **The verifier satisfies every condition of the QMA promise but polynomial time.** With the
polynomials $m(n) = 2n + 2$ (witness), $a(n) = 38 n + 23$ (ancillas) and a gate-count polynomial,
the gate generator of the verifier satisfies: the gate bound; well-formedness on
$n + m(n) + a(n) > 0$ qubits; completeness $c(n)$ on yes-instances; and soundness $s(n)$ on
no-instances of the 2-local Hamiltonian problem. -/
theorem lhGates_spec :
    (∀ x, (lhGates x).length ≤ sizePoly.eval x.length) ∧
    (∀ x, ∀ g ∈ lhGates x,
      QGateWellFormed (x.length + witnessPoly.eval x.length + ancillaPoly.eval x.length) g) ∧
    (∀ x : List Bool, 0 < x.length + witnessPoly.eval x.length + ancillaPoly.eval x.length) ∧
    (∀ x ∈ LocalHamYes,
      ∃ ψ : Fin (2 ^ witnessPoly.eval x.length) → ℂ, sqNorm ψ = 1 ∧
        ((lhCompleteness x.length : ℚ) : ℝ) ≤ acceptProb
          (applyCircuit (x.length + witnessPoly.eval x.length + ancillaPoly.eval x.length)
            (lhGates x)
            (initState x (witnessPoly.eval x.length) (ancillaPoly.eval x.length) ψ))) ∧
    (∀ x ∈ LocalHamNo,
      ∀ ψ : Fin (2 ^ witnessPoly.eval x.length) → ℂ, sqNorm ψ = 1 →
        acceptProb
          (applyCircuit (x.length + witnessPoly.eval x.length + ancillaPoly.eval x.length)
            (lhGates x)
            (initState x (witnessPoly.eval x.length) (ancillaPoly.eval x.length) ψ)) ≤
          ((lhSoundness x.length : ℚ) : ℝ)) :=
  ⟨lhGates_length_le, lhGates_wellFormed, register_pos, lhGates_complete, lhGates_sound⟩

/-- **The 2-local Hamiltonian problem has a QMA verifier, given polynomial-time generation.** If
the gate generator of the verifier is polynomial-time computable, the 2-local Hamiltonian problem
satisfies the QMA promise with the rational thresholds
$c(n) = \frac12 + \frac{1}{16 (17 n + 3)(n + 1)}$ and $s(n) = \frac12 - \frac{1}{16 (17 n + 3)(n +
1)}$, which depend only on the input length $n$. -/
theorem localHam_qmaPromiseWith (hpoly : LHGatesPolyTime) :
    QMAPromiseWith (fun x => ((lhCompleteness x.length : ℚ) : ℝ))
      (fun x => ((lhSoundness x.length : ℚ) : ℝ)) LocalHamYes LocalHamNo :=
  ⟨witnessPoly, ancillaPoly, sizePoly, lhGates, hpoly, lhGates_length_le, lhGates_wellFormed,
    lhGates_complete, lhGates_sound⟩

end Cslib.Complexity.Classes.QMA.LocalHamiltonian
