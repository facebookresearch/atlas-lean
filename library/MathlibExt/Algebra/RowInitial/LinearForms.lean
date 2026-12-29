/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import MathlibExt.Algebra.RowInitial.Offsets

/-!
# Row forms and their offset inequalities

Only rows that can pivot on a variable of the proposed monomial participate in
these inequalities. For a row-linear matrix, a row form has weight zero exactly when
it is zero.
-/

open MvPolynomial Finset

public section

namespace RowInitial

variable {K : Type*} [Field K] {m n : ℕ}

local notation "V" => Fin m × Fin n
local notation "P" => MvPolynomial V K

variable (L : Matrix (Fin m) (Fin n) (MvPolynomial (Fin m × Fin n) K))
  (o : MonomialOrder (Fin m × Fin n)) (M : Fin m × Fin n →₀ ℕ)

/-- A linear combination of the entries of one row. -/
@[expose] public noncomputable def form (i : Fin m) (b : Fin n → K) : P :=
  ∑ j, b j • L i j

/-- Every exponent in an entry of row `i` is a single variable from that row. -/
@[expose] public def RowLinear : Prop :=
  ∀ i j, ∀ e ∈ (L i j).support, ∃ k, e = Finsupp.single (i, k) 1

/-- The proposed monomial contains the leading variable of `q` in row `i`. -/
@[expose] public def Hits (i : Fin m) (q : P) : Prop :=
  ∃ k, (i, k) ∈ M.support ∧ o.degree q = Finsupp.single (i, k) 1

/-- The rows admitting a pivot on the proposed monomial. -/
@[expose] public noncomputable def active : Finset (Fin m) := by
  classical
  exact univ.filter fun i => ∃ b, Hits o M i (form L i b)

/-- The degree of the row combination in the monomial order `o`, viewed in `o.syn`. -/
@[expose] public noncomputable def wt (i : Fin m) (b : Fin n → K) : o.syn :=
  o.toSyn (o.degree (form L i b))

/-- For every family of coefficient vectors summing to zero over `S`, each row `i ∈ S`
whose form hits `M` has a competitor `j ∈ S` distinct from `i`. The competitor's weight
must be nonzero and, after adding the row offsets `u`, at least that of row `i`. -/
@[expose] public def Feasible (S : Finset (Fin m)) (u : Fin m → o.syn) : Prop :=
  ∀ (b : Fin m → Fin n → K), (∑ i ∈ S, b i) = 0 → ∀ i ∈ S, Hits o M i (form L i (b i)) →
    ∃ j ∈ S, j ≠ i ∧ wt L o j (b j) ≠ 0 ∧ wt L o i (b i) + u i ≤ wt L o j (b j) + u j

variable {L o M}

/-- A row `i` is active exactly when some coefficient vector gives a row form that hits `M`
in the monomial order `o`. -/
public lemma mem_active {i : Fin m} :
    i ∈ active L o M ↔ ∃ b, Hits o M i (form L i b) := by
  classical
  simp [active]

/-- A polynomial that hits `M` in row `i` is nonzero. -/
public lemma Hits.ne_zero {i : Fin m} {q : P} (h : Hits o M i q) : q ≠ 0 := by
  obtain ⟨k, _, hk⟩ := h
  apply o.ne_zero_of_degree_ne_zero
  simp [hk]

/-- For a row-linear matrix `L`, every exponent in the support of a linear combination of
row `i` is `Finsupp.single (i, k) 1` for some column `k`. -/
public lemma RowLinear.support (h : RowLinear L) {i : Fin m} {b : Fin n → K}
    {e : V →₀ ℕ} (he : e ∈ (form L i b).support) : ∃ k, e = Finsupp.single (i, k) 1 := by
  rw [mem_support_iff, form, coeff_sum] at he
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero he
  rw [coeff_smul] at hj
  apply h i j e
  rw [mem_support_iff]
  exact fun hz => hj (by rw [hz, smul_zero])

/-- For a row-linear matrix `L`, every nonzero row combination has nonzero weight in any
monomial order `o`. -/
public lemma RowLinear.wt_ne_zero (h : RowLinear L) (o : MonomialOrder V)
    {i : Fin m} {b : Fin n → K} (hb : form L i b ≠ 0) : wt L o i b ≠ 0 := by
  obtain ⟨k, hk⟩ := h.support (o.degree_mem_support hb)
  simp [wt, hk]

private lemma finite_weights (h : RowLinear L) (o : MonomialOrder V) (i : Fin m) :
    (Set.range (wt L o i)).Finite := by
  apply ((Set.finite_range (fun k : Fin n => o.toSyn (Finsupp.single (i, k) 1))).insert 0).subset
  rintro _ ⟨b, rfl⟩
  by_cases hz : form L i b = 0
  · exact Or.inl (by simp [wt, hz])
  obtain ⟨k, hk⟩ := h.support (o.degree_mem_support hz)
  exact Set.mem_insert_of_mem _ ⟨k, by rw [wt, hk]⟩

private lemma pad_family {S : Finset (Fin m)} (i r : S) (hne : i ≠ r) (v : Fin n → K) :
    ∃ b : S → Fin n → K, ∑ j, b j = 0 ∧ b i = v ∧ ∀ j, j ≠ i → j ≠ r → b j = 0 := by
  refine ⟨fun j => (if j = i then v else 0) - (if j = r then v else 0), ?_, ?_, ?_⟩
  · simp [sum_sub_distrib]
  · simp [hne]
  · intro j hji hjr
    simp [hji, hjr]

/-- Let `L` be row-linear over a field and `S = active L o M`. If no offsets are feasible
on `S`, then `S` is nonempty and there are coefficient vectors `b i j` with `∑ j, b i j = 0`
for each `i`. Each diagonal form `form L i (b i i)` hits `M`. The diagonal weight sum strictly
exceeds the sum for every nonidentity permutation `σ` of `S` for which all the forms
`form L (σ i) (b i (σ i))` are nonzero. -/
theorem select_families (h : RowLinear L) (S : Finset (Fin m)) (hs : S = active L o M)
    (hf : ¬∃ u, Feasible L o M S u) :
    Nonempty S ∧ ∃ b : S → S → Fin n → K, (∀ i, ∑ j, b i j = 0) ∧
      (∀ i : S, Hits o M i (form L i (b i i))) ∧
      ∀ σ : Equiv.Perm S, σ ≠ 1 → (∀ i, form L (σ i) (b i (σ i)) ≠ 0) →
        ∑ i, wt L o (σ i) (b i (σ i)) < ∑ i : S, wt L o i (b i i) := by
  classical
  let C : Set (S × (S → o.syn)) := {c | ∃ b : S → Fin n → K,
    ∑ j, b j = 0 ∧ Hits o M c.1 (form L c.1 (b c.1)) ∧ ∀ j, c.2 j = wt L o j (b j)}
  have hc : C.Finite := by
    apply ((Set.finite_univ (α := S)).prod
      (Set.Finite.pi' (fun i : S => finite_weights h o i))).subset
    rintro c ⟨b, _, _, hb⟩
    exact ⟨Set.mem_univ _, fun j => ⟨b j, (hb j).symm⟩⟩
  have pad (i r : S) (hne : i ≠ r) :
      ∃ p, (i, p) ∈ C ∧ ∀ j, j ≠ i → p j ≠ 0 → j = r := by
    obtain ⟨v, hv⟩ := mem_active.mp (show i.val ∈ active L o M by rw [← hs]; exact i.property)
    obtain ⟨b, hb, hi, hj⟩ := pad_family i r hne v
    refine ⟨fun j => wt L o j (b j), ⟨b, hb, by simpa [hi] using hv, fun _ => rfl⟩, ?_⟩
    intro j hji hn
    by_contra hjr
    exact hn (by simp [wt, hj j hji hjr, form])
  have fail : ¬∃ u : S → o.syn, ∀ c ∈ C, ∃ j, j ≠ c.1 ∧ c.2 j ≠ 0 ∧
      c.2 c.1 + u c.1 ≤ c.2 j + u j := by
    rintro ⟨u, hu⟩
    let v (i : Fin m) := if hi : i ∈ S then u ⟨i, hi⟩ else 0
    have hv (i : S) : v i = u i := by simp [v, i.property]
    apply hf
    refine ⟨v, fun b hb i hi hh => ?_⟩
    let x : S := ⟨i, hi⟩
    have hb' : ∑ j : S, b j = 0 := by rwa [← S.sum_subtype (fun _ => Iff.rfl) b]
    obtain ⟨j, hj, hn, hle⟩ := hu (x, fun j => wt L o j (b j))
      ⟨fun j => b j, hb', hh, fun _ => rfl⟩
    refine ⟨j, j.property, fun he => hj (Subtype.ext he), hn, ?_⟩
    change wt L o x (b x) + v x ≤ wt L o j (b j) + v j
    rwa [hv, hv]
  obtain ⟨hne, p, hp, hlt⟩ := select_columns (fun x => by rw [← o.bot_eq_zero]; exact bot_le)
    C hc pad fail
  change ∀ i : S, ∃ b : S → Fin n → K, ∑ j, b j = 0 ∧ Hits o M i (form L i (b i)) ∧
    ∀ j, p i j = wt L o j (b j) at hp
  choose b hb hi he using hp
  refine ⟨hne, b, hb, hi, fun σ hσ hn => ?_⟩
  simp_rw [← he]
  apply hlt σ hσ
  intro i
  rw [he]
  exact h.wt_ne_zero o (hn i)

end RowInitial
