/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OrbitSeries.PoleBounds
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Tactic.Ring

/-!
# Rationality for graded subquotients

Use pairs of families `Q ≤ P` of subspaces inside a fixed Noetherian module. Multiplication
by a homogeneous generator gives two new pairs, for its kernel and cokernel. Both pairs are
annihilated by one more generator, so the recurrence never changes the scalar algebra.
-/

@[expose] public noncomputable section

namespace MathlibExt.OrbitSeries

open Module PowerSeries

variable {k M N : Type*} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- The series of the ranks over `k` of a family of subspaces indexed by natural numbers.
As for `Module.finrank`, an infinite-dimensional piece contributes zero. -/
def hilbert (P : ℕ → Submodule k M) : PowerSeries ℚ :=
  mk fun m => (finrank k (P m) : ℚ)

/-- Image of a family of subspaces under `f`, with the degree increased by `d`.
The pieces below `d` are zero. -/
def shiftMap (f : M →ₗ[k] N) (d : ℕ) (P : ℕ → Submodule k M) (m : ℕ) : Submodule k N :=
  if d ≤ m then (P (m - d)).map f else ⊥

/-- In each degree, the vectors of `P` sent to the piece of `Q` of degree `d` higher. -/
def preimagePiece (f : M →ₗ[k] N) (d : ℕ) (P : ℕ → Submodule k M)
    (Q : ℕ → Submodule k N) (m : ℕ) : Submodule k M := P m ⊓ (Q (m + d)).comap f

variable {P Q : ℕ → Submodule k M} {T : ℕ → Submodule k N}

/-- In degree `m + d` the shifted image is the image of the piece of degree `m`. -/
@[simp] theorem shiftMap_add (f : M →ₗ[k] N) (d : ℕ) (P : ℕ → Submodule k M) (m : ℕ) :
    shiftMap f d P (m + d) = (P m).map f := by simp [shiftMap]

/-- A shifted image is contained in `T` precisely when `f` takes each piece of `P` into
that of `T` in degree `d` higher. -/
theorem shiftMap_le_iff {f : M →ₗ[k] N} {d : ℕ} :
    shiftMap f d P ≤ T ↔ ∀ m, ∀ v ∈ P m, f v ∈ T (m + d) := by
  constructor
  · intro h m v hv
    have he := h (m + d)
    rw [shiftMap_add] at he
    exact he ⟨v, hv, rfl⟩
  · intro h m
    by_cases hd : d ≤ m
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
      rw [shiftMap_add, Submodule.map_le_iff_le_comap]
      exact fun v hv => h n v hv
    · simp [shiftMap, hd]

private theorem rank_increment (f : M →ₗ[k] N) (U : Submodule k M) (V : Submodule k N)
    [FiniteDimensional k U] [FiniteDimensional k V] :
    (finrank k (V ⊔ U.map f : Submodule k N) : ℚ) - finrank k V =
      (finrank k U : ℚ) - finrank k (U ⊓ V.comap f : Submodule k M) := by
  have hv := V.mkQ.rank_map_add_rank_inf_ker (V ⊔ U.map f)
  have hu := (V.mkQ.comp f).lift_rank_map_add_rank_inf_ker U
  have hz : V.map V.mkQ = ⊥ := by
    apply bot_unique
    rw [Submodule.map_le_iff_le_comap, ← LinearMap.ker, Submodule.ker_mkQ]
  rw [Submodule.map_sup, hz, bot_sup_eq, Submodule.ker_mkQ, inf_eq_right.mpr le_sup_left] at hv
  rw [Submodule.map_comp, LinearMap.ker_comp, Submodule.ker_mkQ] at hu
  simp only [← Module.finrank_eq_rank, Cardinal.lift_natCast, ← Nat.cast_add, Nat.cast_inj] at hv hu
  rw [← hv, ← hu, Nat.cast_add, Nat.cast_add]
  ring

/-- For degreewise finite-dimensional `P` and `T`, adjoining a shifted image to `T` adds
the shifted series of `P` less the shifted series of the vectors mapping into `T`. -/
theorem hilbert_sup_shiftMap (f : M →ₗ[k] N) (d : ℕ) (hP : ∀ m, FiniteDimensional k (P m))
    (hT : ∀ m, FiniteDimensional k (T m)) :
    hilbert (T ⊔ shiftMap f d P) - hilbert T =
      X ^ d * (hilbert P - hilbert (preimagePiece f d P T)) := by
  ext m
  rw [coeff_X_pow_mul']
  split
  · rename_i hd
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
    simp only [map_sub, hilbert, coeff_mk, Nat.add_sub_cancel]
    rw [show (T ⊔ shiftMap f d P) (n + d) = T (n + d) ⊔ (P n).map f by
      rw [Pi.sup_apply, shiftMap_add]]
    exact rank_increment f (P n) (T (n + d))
  · rename_i hd
    simp only [hilbert, map_sub, coeff_mk]
    rw [show (T ⊔ shiftMap f d P) m = T m by simp [shiftMap, hd], sub_self]

variable {A ι : Type*} [CommRing A] [Module A M] [Module A N] {x : ι → A} {w : ι → ℕ}

/-- Each scalar `x i` takes the piece of degree `m` into that of degree `m + w i`. -/
def Stable (x : ι → A) (w : ι → ℕ) (P : ℕ → Submodule k M) : Prop :=
  ∀ i m, ∀ v ∈ P m, x i • v ∈ P (m + w i)

/-- The degreewise sum of two families stable under the same weighted scalars is stable. -/
theorem Stable.sup (hP : Stable x w P) (hQ : Stable x w Q) : Stable x w (P ⊔ Q) := by
  intro i m v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
  rw [smul_add]
  exact Submodule.add_mem_sup (hP i m a ha) (hQ i m b hb)

/-- A shifted image of a stable family is stable when the map commutes with the generators. -/
theorem Stable.shiftMap (hP : Stable x w P) (f : M →ₗ[k] N) (d : ℕ)
    (hf : ∀ i v, f (x i • v) = x i • f v) : Stable x w (shiftMap f d P) := by
  intro i m v hv
  by_cases hd : d ≤ m
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
    rw [shiftMap_add] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    rw [add_right_comm, shiftMap_add]
    exact ⟨x i • u, hP i n u hu, hf i u⟩
  · have e : OrbitSeries.shiftMap f d P m = ⊥ := ite_eq_right hd
    rw [e, Submodule.mem_bot] at hv
    rw [hv, smul_zero]
    exact Submodule.zero_mem _

/-- For stable families `P` and `T` and a map commuting with the generators, the pieces of
`P` sent into those of `T` in degree `d` higher are stable. -/
theorem Stable.preimagePiece (hP : Stable x w P) (hT : Stable x w T) (f : M →ₗ[k] N) (d : ℕ)
    (hf : ∀ i v, f (x i • v) = x i • f v) : Stable x w (preimagePiece f d P T) := by
  intro i m v hv
  refine ⟨hP i m v hv.1, ?_⟩
  change f (x i • v) ∈ T (m + w i + d)
  rw [hf, add_right_comm]
  exact hT i (m + d) (f v) hv.2

variable [Algebra k A] [IsScalarTower k A M]

private def total (gen : Algebra.adjoin k (Set.range x) = ⊤) (hP : Stable x w P) :
    Submodule A M where
  carrier := ↑(⨆ i, P i)
  add_mem' := (⨆ i, P i).add_mem
  zero_mem' := (⨆ i, P i).zero_mem
  smul_mem' := by
    intro a
    have ha : a ∈ Algebra.adjoin k (Set.range x) := gen.symm ▸ Algebra.mem_top
    change ∀ ⦃v⦄, v ∈ ⨆ i, P i → a • v ∈ ⨆ i, P i
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      intro v hv
      refine Submodule.iSup_induction P (motive := fun u => x i • u ∈ ⨆ j, P j) hv
        (fun m u hu => Submodule.mem_iSup_of_mem (m + w i) (hP i m u hu)) ?_ ?_
      · simp
      · intro a b ha hb
        rw [smul_add]
        exact Submodule.add_mem _ ha hb
    | algebraMap r =>
      intro v hv
      rw [IsScalarTower.algebraMap_smul]
      exact Submodule.smul_mem _ r hv
    | add a b _ _ ha hb =>
      intro v hv
      rw [add_smul]
      exact Submodule.add_mem _ (ha hv) (hb hv)
    | mul a b _ _ ha hb =>
      intro v hv
      rw [mul_smul]
      exact ha (hb hv)

private theorem piece_of_total (gen : Algebra.adjoin k (Set.range x) = ⊤)
    (hQ : Stable x w Q) (ind : iSupIndep P) (le : Q ≤ P) (m : ℕ) :
    (total gen hQ).restrictScalars k ⊓ P m = Q m := by
  change (⨆ i, Q i) ⊓ P m = Q m
  apply le_antisymm _ (le_inf (le_iSup Q m) (le m))
  have h : (⨆ i, Q i) ≤ Q m ⊔ ⨆ j, ⨆ _ : j ≠ m, P j := by
    apply iSup_le
    intro i
    by_cases hi : i = m
    · subst i; exact le_sup_left
    · exact (le i).trans (le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl))
  refine (inf_le_inf_right _ h).trans ?_
  rw [sup_inf_assoc_of_le _ (le m), (iSupIndep_def.mp ind m).symm.eq_bot, sup_bot_eq]

section

variable [noeth : IsNoetherian A M]
include noeth

/-- Inside an independent family of subspaces of a Noetherian module over the algebra
generated by `x`, one can prove a property of stable subfamilies by descending from larger ones. -/
theorem stable_induction (gen : Algebra.adjoin k (Set.range x) = ⊤) (ind : iSupIndep P)
    {motive : (ℕ → Submodule k M) → Prop}
    (step : ∀ V ≤ P, Stable x w V → (∀ W ≤ P, Stable x w W → V < W → motive W) → motive V)
    (le : Q ≤ P) (hQ : Stable x w Q) : motive Q := by
  by_contra hn
  let bad := {U : Submodule A M | ∃ V ≤ P, ∃ hV : Stable x w V, U = total gen hV ∧ ¬ motive V}
  obtain ⟨_, ⟨V, hv, hV, rfl, hbad⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr noeth bad
    ⟨_, Q, le, hQ, rfl, hn⟩
  apply hbad
  apply step V hv hV
  intro W hw hW hvw
  by_contra h
  apply hmax (total gen hW) ⟨W, hw, hW, rfl, h⟩
  refine lt_of_le_of_ne ?_ ?_
  · apply (Submodule.restrictScalars_le k).mp
    exact iSup_mono hvw.le
  · intro eq
    apply hvw.ne
    funext m
    rw [← piece_of_total gen hV ind hv m, ← piece_of_total gen hW ind hw m, eq]

private theorem killed_polynomial (gen : Algebra.adjoin k (Set.range x) = ⊤)
    (ind : iSupIndep P) (le : Q ≤ P) (hQ : Stable x w Q)
    (kill : ∀ i m, ∀ v ∈ P m, x i • v ∈ Q (m + w i)) :
    ∃ B : Polynomial ℚ, hilbert P - hilbert Q = (B : PowerSeries ℚ) := by
  classical
  revert kill
  refine stable_induction gen ind (motive := fun V =>
    (∀ i m, ∀ v ∈ P m, x i • v ∈ V (m + w i)) →
    ∃ B : Polynomial ℚ, hilbert P - hilbert V = (B : PowerSeries ℚ)) ?_ le hQ
  intro V hv _ ih h
  by_cases he : V = P
  · exact ⟨0, by simp [he]⟩
  obtain ⟨m, hm⟩ := Function.ne_iff.mp he
  let W (j : ℕ) := if j = m then P j else V j
  have hw : W ≤ P := by intro j; unfold W; split <;> simp [hv j]
  have hvw : V ≤ W := by intro j; unfold W; split <;> simp [hv j]
  have hW : Stable x w W := fun i j v h' => hvw _ (h i j v (hw j h'))
  have lt : V < W := lt_of_le_of_ne hvw fun e => hm (by rw [e]; simp [W])
  obtain ⟨B, hB⟩ := ih W hw hW lt fun i j v h' => hvw _ (h i j v h')
  refine ⟨B + Polynomial.monomial m ((finrank k (P m) : ℚ) - finrank k (V m)), ?_⟩
  rw [Polynomial.coe_add, ← hB, ← sub_add_sub_cancel (hilbert P) (hilbert W) (hilbert V)]
  congr 1
  ext j
  rw [map_sub, hilbert, hilbert, coeff_mk, coeff_mk, Polynomial.coeff_coe,
    Polynomial.coeff_monomial]
  by_cases hj : j = m
  · subst j
    rw [show W m = P m by simp [W], Finsupp.single_eq_same]
  · rw [show W j = V j by simp [W, hj], sub_self, Finsupp.single_eq_of_ne hj]

private theorem weighted_numerator (gen : Algebra.adjoin k (Set.range x) = ⊤)
    (s : Finset ι) (ind : iSupIndep P) (fin : ∀ m, FiniteDimensional k (P m))
    (le : Q ≤ P) (hP : Stable x w P) (hQ : Stable x w Q)
    (kill : ∀ i ∉ s, ∀ m, ∀ v ∈ P m, x i • v ∈ Q (m + w i)) :
    ∃ B : Polynomial ℚ, ((∏ i ∈ s, (1 - Polynomial.X ^ w i) : Polynomial ℚ) : PowerSeries ℚ) *
      (hilbert P - hilbert Q) = (B : PowerSeries ℚ) := by
  classical
  induction s using Finset.induction_on generalizing P Q with
  | empty =>
    obtain ⟨B, hB⟩ := killed_polynomial gen ind le hQ (fun i => kill i (by simp))
    exact ⟨B, by simpa using hB⟩
  | @insert i s hi ih =>
    let f := (LinearMap.lsmul A M (x i)).restrictScalars k
    have hf (j : ι) (v : M) : f (x j • v) = x j • f v := smul_comm (x i) (x j) v
    let V := Q ⊔ shiftMap f (w i) P
    let U := preimagePiece f (w i) P Q
    have hv : V ≤ P := sup_le le (shiftMap_le_iff.mpr (hP i))
    have hu : U ≤ P := fun _ => inf_le_left
    have hqu : Q ≤ U := fun m v h => ⟨le m h, hQ i m v h⟩
    have hqv : Q ≤ V := le_sup_left
    have hV : Stable x w V := hQ.sup (hP.shiftMap f _ hf)
    have hU : Stable x w U := hP.preimagePiece hQ f _ hf
    have hvi : shiftMap f (w i) P ≤ V := le_sup_right
    have finQ (m : ℕ) := Submodule.finiteDimensional_of_le (le m)
    have finU (m : ℕ) := Submodule.finiteDimensional_of_le (hu m)
    obtain ⟨B, hB⟩ := ih ind fin hv hP hV (by
      intro j hj m v h
      by_cases e : j = i
      · subst j; exact shiftMap_le_iff.mp hvi m v h
      · exact hqv _ (kill j (by simp [e, hj]) m v h))
    obtain ⟨C, hC⟩ := ih (ind.mono hu) finU hqu hU hQ (by
      intro j hj m v h
      by_cases e : j = i
      · subst j; exact h.2
      · exact kill j (by simp [e, hj]) m v (hu _ h))
    have he : hilbert V - hilbert Q = X ^ w i * (hilbert P - hilbert U) :=
      hilbert_sup_shiftMap f (w i) fin finQ
    refine ⟨B - Polynomial.X ^ w i * C, ?_⟩
    rw [Finset.prod_insert hi, Polynomial.coe_sub B, Polynomial.coe_mul (Polynomial.X ^ w i),
      Polynomial.coe_pow, Polynomial.coe_X, ← hB, ← hC, Polynomial.coe_mul, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
    rw [show hilbert V = X ^ w i * (hilbert P - hilbert U) + hilbert Q from sub_eq_iff_eq_add.mp he]
    ring

/-- In a Noetherian module over a `k`-algebra generated by finitely many `x i` of positive
weights, the difference of the series of nested stable families `Q ≤ P` has pole order at most
the number of generators at one, provided `P` has independent, finite-dimensional pieces. -/
theorem poleBound_sub [Fintype ι] (gen : Algebra.adjoin k (Set.range x) = ⊤)
    (pos : ∀ i, 0 < w i) (ind : iSupIndep P) (fin : ∀ m, FiniteDimensional k (P m))
    (le : Q ≤ P) (hP : Stable x w P) (hQ : Stable x w Q) :
    PoleBound (hilbert P - hilbert Q) (Fintype.card ι) := by
  obtain ⟨B, hB⟩ := weighted_numerator gen Finset.univ ind fin le hP hQ (by simp)
  exact PoleBound.of_weights Finset.univ w (fun i _ => pos i) hB

end

variable {F G : PowerSeries ℚ} {n m : ℕ} {a b c d : ℚ}

/-- Both coefficients of the zero series vanish at every exponent. -/
theorem PoleJet.zero (n : ℕ) : PoleJet 0 n 0 0 := by
  refine ⟨0, 1, fun i => ?_, by simp, by simp, by simp, by simp⟩
  rw [Polynomial.coeff_one]
  split <;> simp

/-- At a fixed exponent, addition adds both coefficients. -/
theorem PoleJet.add (h : PoleJet F n a b) (g : PoleJet G n c d) :
    PoleJet (F + G) n (a + c) (b + d) := by
  simpa only [zero_sub, sub_neg_eq_add] using h.sub ((PoleJet.zero n).sub g)

/-- Suppose `PoleJet G (n + 1) 0 b` and `PoleBound F m` hold and every coefficient of `F`
lies between zero and the corresponding coefficient of `G`. Then there exists `c` with
`0 ≤ c ≤ b` and `PoleJet F (n + 1) 0 c`. -/
theorem PoleJet.dominate (g : PoleJet G (n + 1) 0 b) (h : PoleBound F m)
    (hp : ∀ j, 0 ≤ coeff j F) (hle : ∀ j, coeff j F ≤ coeff j G) :
    ∃ c, PoleJet F (n + 1) 0 c ∧ 0 ≤ c ∧ c ≤ b := by
  obtain ⟨a, c, hF⟩ := h.of_le ⟨_, _, g⟩ hp hle
  have ha := le_antisymm (hF.leading_le g hle) (hF.nonneg hp)
  subst a
  obtain ⟨_, h₁⟩ := hF.lower
  obtain ⟨_, h₂⟩ := g.lower
  exact ⟨c, hF, h₁.nonneg hp, h₁.leading_le h₂ hle⟩

/-- By `Submodule.finrank_mono`, the series coefficients are monotone under inclusion when
every piece of the larger family is finite-dimensional. -/
theorem hilbert_mono (le : Q ≤ P) (fin : ∀ j, FiniteDimensional k (P j)) (j : ℕ) :
    coeff j (hilbert Q) ≤ coeff j (hilbert P) := by
  simp only [hilbert, coeff_mk, Nat.cast_le]
  exact Submodule.finrank_mono (le j)

/-- Suppose a commutative algebra `A` over a field `k` is generated by finitely many `x i`
of positive weights `w i`, and `M` is a Noetherian `A`-module with compatible `k`-action.
Let `Q ≤ P` be families of subspaces of `M`, with `Q` stable under the weighted generators
and `P` independent with finite-dimensional pieces. Let `I ≤ H` be scalar families, with `H`
stable under the same generators, finite-dimensional in each degree and containing one in
degree zero. Suppose `H` sends `P` into `P` and `I` sends `P` into `Q` by addition of degrees.
If `PoleJet (hilbert H - hilbert I) (n + 1) 0 b` holds, there exists `c` such that
`PoleJet (hilbert P - hilbert Q) (n + 1) 0 c` holds and `b = 0` implies `c = 0`. -/
theorem poleJet_of_annihilator [IsNoetherian A M] [Finite ι]
    (gen : Algebra.adjoin k (Set.range x) = ⊤) (pos : ∀ i, 0 < w i)
    (ind : iSupIndep P) (fin : ∀ j, FiniteDimensional k (P j))
    (le : Q ≤ P) (hQ : Stable x w Q)
    {H I : ℕ → Submodule k A} (one : 1 ∈ H 0) (hH : Stable x w H)
    (finH : ∀ j, FiniteDimensional k (H j)) (hI : I ≤ H)
    (act : ∀ j m, ∀ a ∈ H j, ∀ v ∈ P m, a • v ∈ P (j + m))
    (kill : ∀ j m, ∀ a ∈ I j, ∀ v ∈ P m, a • v ∈ Q (j + m))
    (jet : PoleJet (hilbert H - hilbert I) (n + 1) 0 b) :
    ∃ c, PoleJet (hilbert P - hilbert Q) (n + 1) 0 c ∧ (b = 0 → c = 0) := by
  let _ := Fintype.ofFinite ι
  refine stable_induction gen ind (motive := fun V => Q ≤ V →
    ∃ c, PoleJet (hilbert P - hilbert V) (n + 1) 0 c ∧ (b = 0 → c = 0)) ?_ le hQ le_rfl
  intro V hv hV ih hqv
  by_cases he : P ≤ V
  · exact ⟨0, by rw [le_antisymm he hv, sub_self]; exact PoleJet.zero _, fun _ => rfl⟩
  obtain ⟨r, v, hvP, hvV⟩ : ∃ r, ∃ v ∈ P r, v ∉ V r := by
    by_contra! h
    exact he fun r v => h r v
  let f := (LinearMap.toSpanSingleton A M v).restrictScalars k
  let W := V ⊔ shiftMap f r H
  have hw : W ≤ P := sup_le hv (shiftMap_le_iff.mpr fun j a ha => act j r a ha v hvP)
  have hW : Stable x w W := hV.sup (hH.shiftMap f r fun i u => mul_smul (x i) u v)
  have hvw : V < W := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro e
    have h : shiftMap f r H ≤ V := e.symm ▸ (show shiftMap f r H ≤ W from le_sup_right)
    have h' := shiftMap_le_iff.mp h 0 1 one
    change (1 : A) • v ∈ V (0 + r) at h'
    rw [one_smul, zero_add] at h'
    exact hvV h'
  have finW (j : ℕ) := Submodule.finiteDimensional_of_le (hw j)
  have finV (j : ℕ) := Submodule.finiteDimensional_of_le (hv j)
  have hbound := poleBound_sub gen pos (ind.mono hw) finW hvw.le hW hV
  have hpos (j : ℕ) : 0 ≤ coeff j (hilbert W - hilbert V) := by
    rw [map_sub]; exact sub_nonneg.mpr (hilbert_mono hvw.le finW j)
  have hle : I ≤ preimagePiece f r H V := fun j a ha =>
    ⟨hI j ha, hqv _ (kill j r a ha v hvP)⟩
  have finK (j : ℕ) : FiniteDimensional k (preimagePiece f r H V j) :=
    Submodule.finiteDimensional_of_le (show preimagePiece f r H V j ≤ H j from inf_le_left)
  have hmaj (j : ℕ) : coeff j (hilbert W - hilbert V) ≤
      coeff j (X ^ r * (hilbert H - hilbert I)) := by
    unfold W
    rw [hilbert_sup_shiftMap f r finH finV, coeff_X_pow_mul', coeff_X_pow_mul']
    split
    · rw [map_sub, map_sub]; exact sub_le_sub_left (hilbert_mono hle finK _) _
    · exact le_rfl
  obtain ⟨c, hc, hc₀, hc₁⟩ := (jet.delay r).dominate hbound hpos hmaj
  obtain ⟨d, hd, hd₀⟩ := ih W hw hW hvw (hqv.trans hvw.le)
  refine ⟨d + c, ?_, fun hb => ?_⟩
  · simpa only [sub_add_sub_cancel, zero_add] using hd.add hc
  · rw [hd₀ hb, zero_add]
    exact le_antisymm (by simpa [hb] using hc₁) hc₀

end MathlibExt.OrbitSeries
