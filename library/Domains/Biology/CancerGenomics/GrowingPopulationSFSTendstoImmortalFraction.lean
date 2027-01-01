/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GrowingPopulationSFS
public import Domains.Biology.PopulationGenetics.Coalescent.SFSGrowth
import Mathlib.Data.Set.Finite.List
import Mathlib.Probability.Independence.Integration

/-!
# Fraction of cells with an infinite line of descent

For the supercritical linear birth–death cell tree of
`Domains.Biology.CancerGenomics.BirthDeathTumourTree`, started from one cell that divides at rate
`b` and dies at rate `d`, `0 ≤ d < b`, under `noiseLaw 0` conditioned on persistence
(`Persists 1 b d`), the fraction `Y(t) / Z(t)` of the cells alive at time `t` that have an
infinite line of descent (`immortalCount` over `popSize`) converges in probability to
`(b - d) / b` (`tendsto_immortalFraction`, Eq. (2) of the source).

## Proof

* The clock coordinates `U` and the division coordinates `V` of all potential cells are
  independent (`iIndepFun_coord`), so events depending on disjoint sets of coordinates are
  independent.
* The family of a cell `c` never dies out (`Imm`) exactly when it has descendants at every
  depth, an event of the division coordinates of `c` and its descendants. Its complement has
  probability `d / b`, the smallest fixed point of `s ↦ d / (b + d) + b / (b + d) s²`, the limit
  of the extinction probabilities by generation `n` (`noiseLaw_imm`).
* Birth times of generation `n` are sums of `n` independent exponential lifetimes; a Chernoff
  bound shows that no generation explodes (`noiseLaw_nonExpl_compl`). Without explosion, a cell
  alive at time `t` has a living descendant at every later time exactly when its family never
  dies out, and finitely many cells are alive at time `t`.
* The cells alive at time `t` form an antichain `S`; the event that they are exactly `S` depends
  only on clocks and division coordinates outside `SubS S` (`noiseLaw_aliveEq_inter`). Under the
  unconditioned law, for a nonempty `S` whose event has positive probability, the indicators that
  these families never die out are independent given the event, with mean `(b - d) / b`, so
  Chebyshev's inequality bounds the deviation of the fraction by `p (1 - p) / (ε² |S|)`
  (`noiseLaw_dev_le`), and all families of `S` die out with probability `(d / b)^|S|`.
* For `d > 0` the last fact bounds the probability that `1 ≤ Z(t) ≤ M` by `(b / d)^M` times the
  probability that the population is alive at time `t` but dies out later, which tends to `0`
  (`tendsto_lateDeath`). For `d = 0` the bound of Chebyshev's inequality is `0`.

## References

* R. Durrett, *Population genetics of neutral mutations in exponentially growing cancer cell
  populations*, Ann. Appl. Probab. 23(1) (2013), 230–250, <https://doi.org/10.1214/11-AAP824>;
  arXiv:1302.2742, Section 1.1, Eq. (2) (`Y₀(t) / Z₀(t) → γ = λ₀ / a₀` in probability).
* N. O'Connell, *Yule approximation for the skeleton of a branching process*, J. Appl. Probab.
  30 (1993), 725–729.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal unitInterval

namespace WantedExt.Biology.CancerGenomics.GrowingPopulationSFSWanted

open Domains.Biology.CancerGenomics.BirthDeathTumourTree
open Domains.Biology.CancerGenomics.GrowingPopulationSFS

/-! ### Independent coordinates -/

/-- The clock coordinate `U` (for `false`) or the division coordinate `V` (for `true`) of a
potential cell. -/
private def coord (j : Cell × Bool) (ω : Noise) : I :=
  bif j.2 then (ω j.1).2.1 else (ω j.1).1

private theorem measurable_coord (j : Cell × Bool) : Measurable (coord j) := by
  rcases j with ⟨c, _ | _⟩
  · exact measurable_fst.comp (measurable_pi_apply c)
  · exact measurable_fst.comp (measurable_snd.comp (measurable_pi_apply c))

private theorem map_coord (m : ℝ≥0) (j : Cell × Bool) :
    (noiseLaw m).map (coord j) = volume := by
  have he : (noiseLaw m).map (fun ω : Noise ↦ ω j.1) = cellLaw m :=
    Measure.infinitePi_map_eval _ j.1
  rcases j with ⟨c, _ | _⟩
  · change (noiseLaw m).map (Prod.fst ∘ fun ω : Noise ↦ ω c) = volume
    rw [← Measure.map_map measurable_fst (measurable_pi_apply c), he, cellLaw,
      Measure.map_fst_prod, measure_univ, one_smul]
  · change (noiseLaw m).map ((Prod.fst ∘ Prod.snd) ∘ fun ω : Noise ↦ ω c) = volume
    rw [← Measure.map_map (measurable_fst.comp measurable_snd) (measurable_pi_apply c), he,
      cellLaw, ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]

private theorem noiseLaw_coord_preimage (m : ℝ≥0) (j : Cell × Bool) {A : Set I}
    (hA : MeasurableSet A) : noiseLaw m (coord j ⁻¹' A) = volume A := by
  rw [← Measure.map_apply (measurable_coord j) hA, map_coord]

private theorem iIndepFun_coord (m : ℝ≥0) : iIndepFun coord (noiseLaw m) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S A hA
  set A' : Cell × Bool → Set I := fun j ↦ if j ∈ S then A j else Set.univ with hA'
  have hA'm : ∀ j, MeasurableSet (A' j) := fun j ↦ by
    simp only [A']
    split_ifs with h
    exacts [hA j h, .univ]
  set C := S.image Prod.fst with hC
  set t : Cell → Set CellNoise := fun c ↦ A' (c, false) ×ˢ (A' (c, true) ×ˢ Set.univ) with ht
  have htm : ∀ c ∈ C, MeasurableSet (t c) := fun c _ ↦ (hA'm _).prod ((hA'm _).prod .univ)
  have hinter : (⋂ j ∈ S, coord j ⁻¹' A j) = Set.pi (C : Set Cell) t := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_pi, Finset.mem_coe, hC,
      Finset.mem_image, ht, Set.mem_prod, Set.mem_univ, and_true, A']
    constructor
    · rintro h c ⟨j, hj, rfl⟩
      refine ⟨?_, ?_⟩
      · split_ifs with h'
        · exact h _ h'
        · trivial
      · split_ifs with h'
        · exact h _ h'
        · trivial
    · intro h j hj
      have := h j.1 ⟨j, hj, rfl⟩
      rcases j with ⟨c, _ | _⟩
      · simpa [hj, coord] using this.1
      · simpa [hj, coord] using this.2
  rw [hinter, noiseLaw, Measure.infinitePi_pi _ htm]
  have hcell : ∀ c, cellLaw m (t c) = ∏ x : Bool, volume (A' (c, x)) := by
    intro c
    simp only [ht, cellLaw, Measure.prod_prod, measure_univ, mul_one, Fintype.prod_bool]
    ring
  simp_rw [hcell]
  rw [← Finset.prod_product' (s := C) (t := Finset.univ) (f := fun c x ↦ volume (A' (c, x)))]
  have hsub : S ⊆ C ×ˢ Finset.univ := fun j hj ↦
    Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hj, Finset.mem_univ _⟩
  rw [← Finset.prod_subset hsub fun j _ hj ↦ by simp [A', hj]]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [show A' (j.1, j.2) = A j by simp [A', hj]]
  exact (noiseLaw_coord_preimage m j (hA j hj)).symm

/-- The σ-algebra generated by the coordinates in `T`. -/
private noncomputable abbrev mT (T : Set (Cell × Bool)) : MeasurableSpace Noise :=
  ⨆ j ∈ T, MeasurableSpace.comap (coord j) inferInstance

private theorem mT_le (T : Set (Cell × Bool)) : mT T ≤ (inferInstance : MeasurableSpace Noise) :=
  iSup₂_le fun j _ ↦ measurable_iff_comap_le.1 (measurable_coord j)

private theorem mT_mono {T₁ T₂ : Set (Cell × Bool)} (h : T₁ ⊆ T₂) : mT T₁ ≤ mT T₂ :=
  biSup_mono h

private theorem measurable_coord_mT {T : Set (Cell × Bool)} {j : Cell × Bool} (hj : j ∈ T) :
    Measurable[mT T] (coord j) :=
  measurable_iff_comap_le.2
    (le_iSup₂ (f := fun j (_ : j ∈ T) ↦ MeasurableSpace.comap (coord j) inferInstance) j hj)

private theorem indep_mT (m : ℝ≥0) {T₁ T₂ : Set (Cell × Bool)} (h : Disjoint T₁ T₂) :
    Indep (mT T₁) (mT T₂) (noiseLaw m) :=
  indep_iSup_of_disjoint (fun j ↦ measurable_iff_comap_le.1 (measurable_coord j))
    ((iIndepFun_iff_iIndep _ _ _).1 (iIndepFun_coord m)) h

private theorem measure_inter_mT (m : ℝ≥0) {T₁ T₂ : Set (Cell × Bool)} (h : Disjoint T₁ T₂)
    {A B : Set Noise} (hA : MeasurableSet[mT T₁] A) (hB : MeasurableSet[mT T₂] B) :
    noiseLaw m (A ∩ B) = noiseLaw m A * noiseLaw m B :=
  (Indep_iff _ _ _).1 (indep_mT m h) A B hA hB

/-! ### Measurability with respect to coordinate σ-algebras -/

private theorem measurable_lifetime_mT (b d : ℝ) {T : Set (Cell × Bool)} {c : Cell}
    (hc : (c, false) ∈ T) : Measurable[mT T] fun ω ↦ lifetime b d ω c :=
  ((Real.measurable_log.comp
    (measurable_subtype_coe.comp (measurable_coord_mT hc))).neg).div_const _

private theorem measurableSet_divides_mT (b d : ℝ) {T : Set (Cell × Bool)} {c : Cell}
    (hc : (c, true) ∈ T) : MeasurableSet[mT T] {ω | Divides b d ω c} :=
  measurableSet_lt (measurable_subtype_coe.comp (measurable_coord_mT hc)) measurable_const

private theorem measurable_birthTime_mT (b d : ℝ) {T : Set (Cell × Bool)} (i : ℕ) :
    ∀ p : List Bool, (∀ q, q <:+ p → q.length < p.length → ((i, q), false) ∈ T) →
      Measurable[mT T] fun ω ↦ birthTime b d ω i p
  | [], _ => measurable_const
  | x :: p, h =>
    (measurable_birthTime_mT b d i p fun q hq hl ↦
      h q (hq.trans (List.suffix_cons x p)) (by simp; omega)).add
      (measurable_lifetime_mT b d (h p (List.suffix_cons x p) (by simp)))

private theorem measurableSet_isBorn_mT (N₀ : ℕ) (b d : ℝ) {T : Set (Cell × Bool)} (i : ℕ) :
    ∀ p : List Bool, (∀ q, q <:+ p → q.length < p.length → ((i, q), true) ∈ T) →
      MeasurableSet[mT T] {ω | IsBorn N₀ b d ω i p}
  | [], _ => MeasurableSet.const _
  | x :: p, h =>
    (measurableSet_isBorn_mT N₀ b d i p fun q hq hl ↦
      h q (hq.trans (List.suffix_cons x p)) (by simp; omega)).inter
      (measurableSet_divides_mT b d (h p (List.suffix_cons x p) (by simp)))

private theorem measurableSet_isAlive_mT (N₀ : ℕ) (b d t : ℝ) {T : Set (Cell × Bool)}
    (c : Cell) (hU : ∀ q, q <:+ c.2 → ((c.1, q), false) ∈ T)
    (hV : ∀ q, q <:+ c.2 → q.length < c.2.length → ((c.1, q), true) ∈ T) :
    MeasurableSet[mT T] {ω | IsAlive N₀ b d ω t c} := by
  have hb := measurable_birthTime_mT b d c.1 c.2 fun q hq _ ↦ hU q hq
  have hl := measurable_lifetime_mT b d (T := T) (c := c) (hU c.2 List.suffix_rfl)
  exact ((measurableSet_isBorn_mT N₀ b d c.1 c.2 hV).inter
    (measurableSet_le hb measurable_const)).inter (measurableSet_lt measurable_const (hb.add hl))

private theorem measurableSet_isAlive (N₀ : ℕ) (b d t : ℝ) (c : Cell) :
    MeasurableSet {ω | IsAlive N₀ b d ω t c} :=
  mT_le Set.univ _ (measurableSet_isAlive_mT N₀ b d t c (fun _ _ ↦ trivial) fun _ _ _ ↦ trivial)

/-! ### The cell tree -/

section Tree

variable {N₀ : ℕ} {b d : ℝ} {ω : Noise}

private theorem birthTime_le_of_suffix (hbd : 0 < b + d) (i : ℕ) {q p : List Bool}
    (h : q <:+ p) : birthTime b d ω i q ≤ birthTime b d ω i p := by
  obtain ⟨l, rfl⟩ := h
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.cons_append, birthTime]
    linarith [lifetime_nonneg hbd ω (i, l ++ q)]

private theorem isBorn_of_suffix (i : ℕ) {q p : List Bool} (h : q <:+ p)
    (hp : IsBorn N₀ b d ω i p) : IsBorn N₀ b d ω i q := by
  obtain ⟨l, rfl⟩ := h
  induction l with
  | nil => simpa using hp
  | cons x l ih =>
    rw [List.cons_append, IsBorn] at hp
    exact ih hp.1

private theorem exists_cons_suffix {q p : List Bool} (h : q <:+ p) (hl : q.length < p.length) :
    ∃ y, (y :: q) <:+ p := by
  obtain ⟨l, rfl⟩ := h
  rcases List.eq_nil_or_concat l with rfl | ⟨l', y, rfl⟩
  · simp at hl
  · exact ⟨y, l', by simp⟩

private theorem death_le_birthTime (hbd : 0 < b + d) {c e : Cell} (h : IsDescendant c e)
    (hl : c.2.length < e.2.length) :
    birthTime b d ω c.1 c.2 + lifetime b d ω c ≤ birthTime b d ω e.1 e.2 := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨y, hy⟩ := exists_cons_suffix h2 hl
  rw [h1]
  exact birthTime_le_of_suffix (ω := ω) hbd c.1 hy

private theorem not_isAlive_of_lt (hbd : 0 < b + d) {t : ℝ} {c e : Cell}
    (hc : IsAlive N₀ b d ω t c) (h : IsDescendant c e) (hl : c.2.length < e.2.length) :
    ¬IsAlive N₀ b d ω t e := fun he ↦ by
  have := death_le_birthTime (ω := ω) hbd h hl
  linarith [hc.2, he.1.2]

/-- The daughter choices `r` lead from `c` to a cell that is born given that `c` is born: every
cell from `c` (included) to the end of `r` (excluded) divides. -/
private def RelBorn (b d : ℝ) (ω : Noise) (c : Cell) : List Bool → Prop
  | [] => True
  | _ :: r => RelBorn b d ω c r ∧ Divides b d ω (c.1, r ++ c.2)

private theorem isBorn_append_iff (i : ℕ) (p : List Bool) : ∀ r : List Bool,
    IsBorn N₀ b d ω i (r ++ p) ↔ IsBorn N₀ b d ω i p ∧ RelBorn b d ω (i, p) r
  | [] => by simp [RelBorn]
  | x :: r => by
    rw [List.cons_append, IsBorn, isBorn_append_iff i p r, RelBorn]
    exact and_assoc

private theorem relBorn_concat (c : Cell) (y : Bool) : ∀ r : List Bool,
    RelBorn b d ω c (r ++ [y]) ↔ Divides b d ω c ∧ RelBorn b d ω (c.1, y :: c.2) r
  | [] => by simp [RelBorn]
  | x :: r => by
    rw [List.cons_append, RelBorn, relBorn_concat c y r, RelBorn]
    simp only [List.append_assoc, List.singleton_append]
    exact and_assoc

private theorem exists_death_bound (hbd : 0 < b + d) : ∀ (n : ℕ) (x : Cell),
    (∀ r : List Bool, r.length = n → ¬RelBorn b d ω x r) →
    ∃ T : ℝ, ∀ r, RelBorn b d ω x r →
      birthTime b d ω x.1 (r ++ x.2) + lifetime b d ω (x.1, r ++ x.2) ≤ T
  | 0, x, h => absurd trivial (h [] rfl)
  | n + 1, x, h => by
    by_cases hx : Divides b d ω x
    · have hy : ∀ y : Bool, ∀ r : List Bool, r.length = n →
          ¬RelBorn b d ω (x.1, y :: x.2) r :=
        fun y r hr hb ↦ h (r ++ [y]) (by simp [hr]) ((relBorn_concat x y r).2 ⟨hx, hb⟩)
      obtain ⟨T0, hT0⟩ := exists_death_bound hbd n _ (hy false)
      obtain ⟨T1, hT1⟩ := exists_death_bound hbd n _ (hy true)
      refine ⟨max (birthTime b d ω x.1 x.2 + lifetime b d ω x) (max T0 T1), fun r hr ↦ ?_⟩
      rcases List.eq_nil_or_concat r with rfl | ⟨r', y, rfl⟩
      · exact le_max_of_le_left (le_of_eq (by simp))
      · rw [List.concat_eq_append] at hr ⊢
        have hr' := ((relBorn_concat x y r').1 hr).2
        have he : r' ++ [y] ++ x.2 = r' ++ (x.1, y :: x.2).2 := by simp
        rw [he]
        cases y
        · exact le_max_of_le_right (le_max_of_le_left (hT0 r' hr'))
        · exact le_max_of_le_right (le_max_of_le_right (hT1 r' hr'))
    · refine ⟨birthTime b d ω x.1 x.2 + lifetime b d ω x, fun r hr ↦ ?_⟩
      rcases List.eq_nil_or_concat r with rfl | ⟨r', y, rfl⟩
      · simp
      · rw [List.concat_eq_append] at hr
        exact absurd ((relBorn_concat x y r').1 hr).1 hx

private theorem exists_isAlive_of_relBorn (hbd : 0 < b + d) {s : ℝ} {x : Cell}
    (hx : IsBorn N₀ b d ω x.1 x.2) (hxs : birthTime b d ω x.1 x.2 ≤ s) : ∀ r : List Bool,
    RelBorn b d ω x r → s < birthTime b d ω x.1 (r ++ x.2) + lifetime b d ω (x.1, r ++ x.2) →
    ∃ r', r' <:+ r ∧ IsAlive N₀ b d ω s (x.1, r' ++ x.2)
  | [], _, hs => ⟨[], List.suffix_rfl, ⟨⟨by simpa using hx, by simpa using hxs⟩, by simpa using hs⟩⟩
  | y :: r, hr, hs => by
    by_cases hb : birthTime b d ω x.1 ((y :: r) ++ x.2) ≤ s
    · exact ⟨y :: r, List.suffix_rfl, ⟨⟨(isBorn_append_iff x.1 x.2 (y :: r)).2 ⟨hx, hr⟩, hb⟩, hs⟩⟩
    · rw [List.cons_append, birthTime] at hb
      obtain ⟨r', hr', ha⟩ := exists_isAlive_of_relBorn hbd hx hxs r hr.1 (not_le.1 hb)
      exact ⟨r', hr'.trans (List.suffix_cons y r), ha⟩

private theorem exists_isAlive_anc (hbd : 0 < b + d) {s : ℝ} (hs : 0 ≤ s) {e : Cell}
    (he : IsBorn N₀ b d ω e.1 e.2) (hd : s < birthTime b d ω e.1 e.2 + lifetime b d ω e) :
    ∃ r', r' <:+ e.2 ∧ IsAlive N₀ b d ω s (e.1, r') := by
  have h0 : IsBorn N₀ b d ω e.1 [] := isBorn_of_suffix e.1 List.nil_suffix he
  have hrel : RelBorn b d ω (e.1, []) e.2 :=
    ((isBorn_append_iff e.1 [] e.2).1 (by simpa using he)).2
  obtain ⟨r', hr', ha⟩ := exists_isAlive_of_relBorn (x := (e.1, [])) hbd h0 hs e.2 hrel
    (by simpa using hd)
  exact ⟨r', hr', by simpa using ha⟩

/-- The cell `c` has descendants at every depth: its family never dies out. -/
private def Imm (b d : ℝ) (c : Cell) : Set Noise :=
  {ω | ∀ n : ℕ, ∃ r : List Bool, r.length = n ∧ RelBorn b d ω c r}

private theorem mem_imm_of_forall (hbd : 0 < b + d) {t : ℝ} {c : Cell}
    (h : ∀ s, t ≤ s → ∃ c', IsDescendant c c' ∧ IsAlive N₀ b d ω s c') : ω ∈ Imm b d c := by
  by_contra hc
  have hc' : ¬∀ n : ℕ, ∃ r : List Bool, r.length = n ∧ RelBorn b d ω c r := hc
  push Not at hc'
  obtain ⟨n, hn⟩ := hc'
  obtain ⟨T, hT⟩ := exists_death_bound hbd n c hn
  obtain ⟨⟨i', p'⟩, ⟨h1, r, hr⟩, ha⟩ := h (max t T) (le_max_left _ _)
  simp only at h1 hr
  subst h1 hr
  have hrel : RelBorn b d ω c r := ((isBorn_append_iff c.1 c.2 r).1 ha.1.1).2
  have := hT r hrel
  have h2 := ha.2
  simp only at h2
  linarith [le_max_right t T]

/-- No explosion: for every time `T`, no member of some generation is born by `T`. -/
private def NonExpl (b d : ℝ) : Set Noise :=
  {ω | ∀ T : ℕ, ∃ n : ℕ, ∀ r : List Bool, r.length = n → IsBorn 1 b d ω 0 r →
    (T : ℝ) < birthTime b d ω 0 r}

private theorem lt_birthTime_of_nonExpl (hbd : 0 < b + d) (hω : ω ∈ NonExpl b d) (T : ℕ) :
    ∃ n, ∀ p : List Bool, n ≤ p.length → IsBorn 1 b d ω 0 p → (T : ℝ) < birthTime b d ω 0 p := by
  obtain ⟨n, hn⟩ := hω T
  refine ⟨n, fun p hp hb ↦ ?_⟩
  have hs : p.drop (p.length - n) <:+ p := List.drop_suffix _ _
  have hl : (p.drop (p.length - n)).length = n := by simp; omega
  exact (hn _ hl (isBorn_of_suffix 0 hs hb)).trans_le (birthTime_le_of_suffix hbd 0 hs)

private theorem forall_of_mem_imm (hbd : 0 < b + d) {t : ℝ} {c : Cell}
    (hc : IsAlive 1 b d ω t c) (hi : ω ∈ Imm b d c) (hne : ω ∈ NonExpl b d) :
    ∀ s, t ≤ s → ∃ c', IsDescendant c c' ∧ IsAlive 1 b d ω s c' := by
  intro s hs
  have h0 : c.1 < 1 := isBorn_of_suffix c.1 List.nil_suffix hc.1.1
  have hc1 : c.1 = 0 := by omega
  obtain ⟨n, hn⟩ := lt_birthTime_of_nonExpl hbd hne ⌈s⌉₊
  obtain ⟨r, hr, hrel⟩ := hi n
  have hborn : IsBorn 1 b d ω c.1 (r ++ c.2) := (isBorn_append_iff c.1 c.2 r).2 ⟨hc.1.1, hrel⟩
  have hlt : s < birthTime b d ω c.1 (r ++ c.2) := by
    rw [hc1] at hborn ⊢
    exact (Nat.le_ceil s).trans_lt (hn _ (by simp [hr]) hborn)
  obtain ⟨r', _, ha⟩ := exists_isAlive_of_relBorn hbd hc.1.1 (hc.1.2.trans hs) r hrel
    (hlt.trans_le (le_add_of_nonneg_right (lifetime_nonneg hbd ω _)))
  exact ⟨(c.1, r' ++ c.2), ⟨rfl, List.suffix_append r' c.2⟩, ha⟩

private theorem finite_isAlive (hbd : 0 < b + d) {t : ℝ} (hne : ω ∈ NonExpl b d) :
    {c | IsAlive 1 b d ω t c}.Finite := by
  obtain ⟨n, hn⟩ := lt_birthTime_of_nonExpl hbd hne ⌈t⌉₊
  refine ((Set.finite_singleton 0).prod (List.finite_length_lt Bool n)).subset ?_
  rintro ⟨i, p⟩ hc
  have hi : i < 1 := isBorn_of_suffix i List.nil_suffix hc.1.1
  have hi0 : i = 0 := by omega
  subst hi0
  refine ⟨rfl, ?_⟩
  by_contra hp
  have h1 := hn p (not_lt.1 hp) hc.1.1
  have h2 : birthTime b d ω 0 p ≤ t := hc.1.2
  linarith [Nat.le_ceil t]

end Tree

/-! ### Families below the cells alive at a time -/

section Families

variable {b d : ℝ}

/-- The division coordinates of `c` and of its descendants. -/
private def Sub (c : Cell) : Set (Cell × Bool) := {j | j.2 = true ∧ IsDescendant c j.1}

/-- The division coordinates of the cells of `S` and of their descendants. -/
private def SubS (S : Finset Cell) : Set (Cell × Bool) := ⋃ c ∈ S, Sub c

private theorem mem_subS {S : Finset Cell} {j : Cell × Bool} :
    j ∈ SubS S ↔ ∃ c ∈ S, j.2 = true ∧ IsDescendant c j.1 := by
  simp only [SubS, Set.mem_iUnion, exists_prop]
  rfl

private theorem sub_subset_subS {S : Finset Cell} {c : Cell} (hc : c ∈ S) : Sub c ⊆ SubS S :=
  fun _ hj ↦ mem_subS.2 ⟨c, hc, hj⟩

private theorem measurableSet_relBorn_mT (b d : ℝ) (c : Cell) : ∀ r : List Bool,
    MeasurableSet[mT (Sub c)] {ω | RelBorn b d ω c r}
  | [] => MeasurableSet.const _
  | _ :: r => (measurableSet_relBorn_mT b d c r).inter
      (measurableSet_divides_mT (c := (c.1, r ++ c.2)) b d ⟨rfl, rfl, List.suffix_append r c.2⟩)

private theorem measurableSet_imm_mT (b d : ℝ) (c : Cell) :
    MeasurableSet[mT (Sub c)] (Imm b d c) := by
  have : Imm b d c = ⋂ n : ℕ, ⋃ r : List Bool,
      {_ω : Noise | r.length = n} ∩ {ω | RelBorn b d ω c r} := by
    ext ω
    simp [Imm]
  rw [this]
  exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun r ↦
    (MeasurableSet.const _).inter (measurableSet_relBorn_mT b d c r)

private theorem measurableSet_imm (b d : ℝ) (c : Cell) : MeasurableSet (Imm b d c) :=
  mT_le _ _ (measurableSet_imm_mT b d c)

private theorem disjoint_sub {c c' : Cell} (h : ¬IsDescendant c c') (h' : ¬IsDescendant c' c) :
    Disjoint (Sub c) (Sub c') := by
  rw [Set.disjoint_left]
  rintro ⟨e, x⟩ ⟨_, h1, h2⟩ ⟨_, h1', h2'⟩
  rcases List.suffix_or_suffix_of_suffix h2 h2' with h3 | h3
  · exact h ⟨h1'.symm.trans h1, h3⟩
  · exact h' ⟨h1.symm.trans h1', h3⟩

/-- The cells alive at time `t` are exactly those of `S`. -/
private def AliveEq (b d t : ℝ) (S : Finset Cell) : Set Noise :=
  {ω | {c | IsAlive 1 b d ω t c} = ↑S}

/-- `S` is an antichain for the descendant relation. -/
private def Antichain (S : Finset Cell) : Prop :=
  ∀ c ∈ S, ∀ c' ∈ S, IsDescendant c c' → c = c'

private theorem length_lt_of_isDescendant {c e : Cell} (h : IsDescendant c e) (hne : c ≠ e) :
    c.2.length < e.2.length := by
  rcases lt_or_eq_of_le h.2.length_le with hl | hl
  · exact hl
  · exact absurd (Prod.ext h.1.symm (h.2.eq_of_length hl)) hne

private theorem aliveEq_eq_empty (hbd : 0 < b + d) (t : ℝ) {S : Finset Cell}
    (hS : ¬Antichain S) : AliveEq b d t S = ∅ := by
  simp only [Antichain, not_forall] at hS
  obtain ⟨c, hc, c', hc', hd, hne⟩ := hS
  refine Set.eq_empty_iff_forall_notMem.2 fun ω hω ↦ ?_
  have hc1 : IsAlive 1 b d ω t c := by
    have : c ∈ {c | IsAlive 1 b d ω t c} := by rw [hω]; exact hc
    exact this
  have hc2 : IsAlive 1 b d ω t c' := by
    have : c' ∈ {c | IsAlive 1 b d ω t c} := by rw [hω]; exact hc'
    exact this
  exact not_isAlive_of_lt hbd hc1 hd (length_lt_of_isDescendant hd hne) hc2

private theorem measurableSet_aliveEq_mT (hbd : 0 < b + d) (t : ℝ) (S : Finset Cell) :
    MeasurableSet[mT (SubS S)ᶜ] (AliveEq b d t S) := by
  by_cases hS : Antichain S
  · have heq : AliveEq b d t S = (⋂ c ∈ S, {ω | IsAlive 1 b d ω t c}) ∩
        ⋂ e ∈ {e : Cell | e ∉ S ∧ ∀ c ∈ S, ¬IsDescendant c e},
          {ω | IsAlive 1 b d ω t e}ᶜ := by
      ext ω
      simp only [AliveEq, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · intro h
        refine ⟨fun c hc ↦ ?_, fun e he ha ↦ he.1 ?_⟩
        · have : c ∈ {c | IsAlive 1 b d ω t c} := by rw [h]; exact hc
          exact this
        · have : e ∈ {c | IsAlive 1 b d ω t c} := ha
          rw [h] at this
          exact this
      · rintro ⟨h1, h2⟩
        ext e
        simp only [Set.mem_ofPred_eq, Finset.mem_coe]
        refine ⟨fun ha ↦ ?_, fun he ↦ h1 e he⟩
        by_contra he
        by_cases hd : ∃ c ∈ S, IsDescendant c e
        · obtain ⟨c, hc, hce⟩ := hd
          exact not_isAlive_of_lt hbd (h1 c hc) hce
            (length_lt_of_isDescendant hce fun h ↦ he (h ▸ hc)) ha
        · push Not at hd
          exact h2 e ⟨he, hd⟩ ha
    rw [heq]
    refine MeasurableSet.inter (Finset.measurableSet_biInter S fun c hc ↦ ?_)
      (MeasurableSet.biInter (Set.to_countable _) fun e he ↦ MeasurableSet.compl ?_)
    · refine measurableSet_isAlive_mT 1 b d t c (fun q _ ↦ ?_) fun q hq hl ↦ ?_
      · simp [mem_subS]
      · rw [Set.mem_compl_iff, mem_subS]
        rintro ⟨c', hc', -, h1, h2⟩
        have hcc : c' = c := hS c' hc' c hc ⟨h1, h2.trans hq⟩
        subst hcc
        exact absurd h2.length_le (not_le.2 hl)
    · refine measurableSet_isAlive_mT 1 b d t e (fun q _ ↦ ?_) fun q hq _ ↦ ?_
      · simp [mem_subS]
      · rw [Set.mem_compl_iff, mem_subS]
        rintro ⟨c', hc', -, h1, h2⟩
        exact he.2 c' hc' ⟨h1, h2.trans hq⟩
  · rw [aliveEq_eq_empty hbd t hS]
    exact @MeasurableSet.empty _ (mT (SubS S)ᶜ)

private theorem measurableSet_aliveEq (hbd : 0 < b + d) (t : ℝ) (S : Finset Cell) :
    MeasurableSet (AliveEq b d t S) :=
  mT_le _ _ (measurableSet_aliveEq_mT hbd t S)

private theorem noiseLaw_aliveEq_inter (hbd : 0 < b + d) (t : ℝ) (S : Finset Cell)
    {G : Set Noise} (hG : MeasurableSet[mT (SubS S)] G) :
    noiseLaw 0 (AliveEq b d t S ∩ G) = noiseLaw 0 (AliveEq b d t S) * noiseLaw 0 G :=
  measure_inter_mT 0 disjoint_compl_left (measurableSet_aliveEq_mT hbd t S) hG

end Families

/-! ### The extinction probability of a family -/

section Extinction

variable {b d : ℝ}

private theorem noiseLaw_divides (hd : 0 ≤ d) (hdb : d < b) (c : Cell) :
    noiseLaw 0 {ω | Divides b d ω c} = ENNReal.ofReal (b / (b + d)) := by
  have hq0 : 0 ≤ b / (b + d) := div_nonneg (by linarith) (by linarith)
  have hq1 : b / (b + d) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have : {ω | Divides b d ω c} = coord (c, true) ⁻¹' Set.Iio (⟨b / (b + d), hq0, hq1⟩ : I) :=
    Set.ext fun _ ↦ Iff.rfl
  rw [this, noiseLaw_coord_preimage 0 _ measurableSet_Iio, unitInterval.volume_Iio]

/-- Assuming `c` is born, at least one descendant of `c` in generation `n` is born. -/
private def BornAt (b d : ℝ) (n : ℕ) (c : Cell) : Set Noise :=
  {ω | ∃ r : List Bool, r.length = n ∧ RelBorn b d ω c r}

private theorem measurableSet_bornAt_mT (b d : ℝ) (n : ℕ) (c : Cell) :
    MeasurableSet[mT (Sub c)] (BornAt b d n c) := by
  have : BornAt b d n c =
      ⋃ r : List Bool, {_ω : Noise | r.length = n} ∩ {ω | RelBorn b d ω c r} := by
    ext ω
    simp [BornAt]
  rw [this]
  exact MeasurableSet.iUnion fun r ↦
    (MeasurableSet.const _).inter (measurableSet_relBorn_mT b d c r)

private theorem imm_eq_iInter (b d : ℝ) (c : Cell) : Imm b d c = ⋂ n, BornAt b d n c := by
  ext ω
  simp [Imm, BornAt]

private theorem bornAt_succ_subset (b d : ℝ) (n : ℕ) (c : Cell) :
    BornAt b d (n + 1) c ⊆ BornAt b d n c := by
  rintro ω ⟨r, hr, hrel⟩
  cases r with
  | nil => simp at hr
  | cons x r => exact ⟨r, by simpa using hr, hrel.1⟩

private theorem bornAt_succ (b d : ℝ) (n : ℕ) (c : Cell) :
    BornAt b d (n + 1) c = {ω | Divides b d ω c} ∩
      (BornAt b d n (c.1, false :: c.2) ∪ BornAt b d n (c.1, true :: c.2)) := by
  ext ω
  constructor
  · rintro ⟨r, hr, hrel⟩
    rcases List.eq_nil_or_concat r with rfl | ⟨r', y, rfl⟩
    · simp at hr
    · rw [List.concat_eq_append] at hr hrel
      obtain ⟨hdiv, hrel'⟩ := (relBorn_concat c y r').1 hrel
      have hl : r'.length = n := by simpa using hr
      refine ⟨hdiv, ?_⟩
      cases y
      · exact Or.inl ⟨r', hl, hrel'⟩
      · exact Or.inr ⟨r', hl, hrel'⟩
  · rintro ⟨hdiv, ⟨r, hr, hrel⟩ | ⟨r, hr, hrel⟩⟩
    · exact ⟨r ++ [false], by simp [hr], (relBorn_concat c false r).2 ⟨hdiv, hrel⟩⟩
    · exact ⟨r ++ [true], by simp [hr], (relBorn_concat c true r).2 ⟨hdiv, hrel⟩⟩

private theorem notMem_sub_daughter (c : Cell) (y : Bool) : (c, true) ∉ Sub (c.1, y :: c.2) := by
  rintro ⟨-, -, h⟩
  have := h.length_le
  simp at this

private theorem not_isDescendant_sibling (c : Cell) {y y' : Bool} (hy : y ≠ y') :
    ¬IsDescendant (c.1, y :: c.2) (c.1, y' :: c.2) := by
  rintro ⟨-, h⟩
  have := h.eq_of_length (by simp)
  simp only [List.cons.injEq, and_true] at this
  exact hy this

/-- The probability that the family of a cell is extinct by generation `n`. -/
private noncomputable def extSeq (b d : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => d / (b + d) + b / (b + d) * extSeq b d n ^ 2

private theorem extSeq_bounds (hd : 0 ≤ d) (hdb : d < b) : ∀ n : ℕ,
    0 ≤ extSeq b d n ∧ extSeq b d n ≤ d / b ∧ extSeq b d n ≤ extSeq b d (n + 1) := by
  have hb : 0 < b := by linarith
  have hq0 : 0 ≤ b / (b + d) := div_nonneg hb.le (by linarith)
  have hp0 : 0 ≤ d / (b + d) := div_nonneg hd (by linarith)
  have hfix : d / (b + d) + b / (b + d) * (d / b) ^ 2 = d / b := by
    field_simp
  intro n
  induction n with
  | zero =>
    refine ⟨le_rfl, div_nonneg hd hb.le, ?_⟩
    simp only [extSeq]
    positivity
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have h0' : 0 ≤ extSeq b d (n + 1) := h0.trans h2
    refine ⟨h0', ?_, ?_⟩
    · change d / (b + d) + b / (b + d) * extSeq b d n ^ 2 ≤ d / b
      rw [← hfix]
      gcongr
    · change d / (b + d) + b / (b + d) * extSeq b d n ^ 2 ≤
        d / (b + d) + b / (b + d) * extSeq b d (n + 1) ^ 2
      gcongr

private theorem tendsto_extSeq (hd : 0 ≤ d) (hdb : d < b) :
    Tendsto (extSeq b d) atTop (𝓝 (d / b)) := by
  have hb : 0 < b := by linarith
  have hmono : Monotone (extSeq b d) :=
    monotone_nat_of_le_succ fun n ↦ (extSeq_bounds hd hdb n).2.2
  have hbdd : BddAbove (Set.range (extSeq b d)) :=
    ⟨d / b, by rintro _ ⟨n, rfl⟩; exact (extSeq_bounds hd hdb n).2.1⟩
  have hL := tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ n, extSeq b d n with hLdef
  have hLle : L ≤ d / b := ciSup_le fun n ↦ (extSeq_bounds hd hdb n).2.1
  have hfix : L = d / (b + d) + b / (b + d) * L ^ 2 := by
    have h1 : Tendsto (fun n ↦ extSeq b d (n + 1)) atTop (𝓝 L) :=
      hL.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n ↦ extSeq b d (n + 1)) atTop
        (𝓝 (d / (b + d) + b / (b + d) * L ^ 2)) := by
      simp only [extSeq]
      exact tendsto_const_nhds.add (tendsto_const_nhds.mul (hL.pow 2))
    exact tendsto_nhds_unique h1 h2
  have h3 : (b + d) * L = d + b * L ^ 2 := by
    calc (b + d) * L = (b + d) * (d / (b + d) + b / (b + d) * L ^ 2) := by rw [← hfix]
      _ = d + b * L ^ 2 := by field_simp
  have h4 : (L - 1) * (b * L - d) = 0 := by linear_combination (-1 : ℝ) * h3
  have hρ1 : d / b < 1 := (div_lt_one hb).2 hdb
  rcases mul_eq_zero.1 h4 with h5 | h5
  · linarith
  · have : L = d / b := by
      field_simp
      linarith
    rwa [this] at hL

private theorem noiseLaw_bornAt_compl (hd : 0 ≤ d) (hdb : d < b) : ∀ (n : ℕ) (c : Cell),
    noiseLaw 0 (BornAt b d n c)ᶜ = ENNReal.ofReal (extSeq b d n)
  | 0, c => by
    have : BornAt b d 0 c = Set.univ := Set.eq_univ_of_forall fun _ ↦ ⟨[], rfl, trivial⟩
    simp [this, extSeq]
  | n + 1, c => by
    have hq0 : 0 ≤ b / (b + d) := div_nonneg (by linarith) (by linarith)
    have hX := (measurableSet_bornAt_mT b d n (c.1, false :: c.2)).compl
    have hY := (measurableSet_bornAt_mT b d n (c.1, true :: c.2)).compl
    have hdivm : MeasurableSet[mT {(c, true)}] {ω | Divides b d ω c} :=
      measurableSet_divides_mT b d rfl
    have hmD : MeasurableSet {ω | Divides b d ω c} := mT_le _ _ hdivm
    have hcompl : (BornAt b d (n + 1) c)ᶜ = {ω | Divides b d ω c}ᶜ ∪
        ({ω | Divides b d ω c} ∩ ((BornAt b d n (c.1, false :: c.2))ᶜ ∩
          (BornAt b d n (c.1, true :: c.2))ᶜ)) := by
      rw [bornAt_succ]
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
      tauto
    have hXY := measure_inter_mT 0 (disjoint_sub (not_isDescendant_sibling c (by decide))
      (not_isDescendant_sibling c (by decide))) hX hY
    have hdisj : Disjoint ({(c, true)} : Set (Cell × Bool))
        (Sub (c.1, false :: c.2) ∪ Sub (c.1, true :: c.2)) := by
      rw [Set.disjoint_singleton_left]
      rintro (h | h)
      exacts [notMem_sub_daughter c false h, notMem_sub_daughter c true h]
    have hD := measure_inter_mT 0 hdisj hdivm
      ((mT_mono Set.subset_union_left _ hX).inter (mT_mono Set.subset_union_right _ hY))
    have ha := (extSeq_bounds hd hdb n).1
    have hq1 : 0 ≤ 1 - b / (b + d) :=
      sub_nonneg.2 ((div_le_one (show 0 < b + d by linarith)).2 (by linarith))
    rw [hcompl, measure_union (disjoint_compl_left.mono_right Set.inter_subset_left)
      (hmD.inter ((mT_le _ _ hX).inter (mT_le _ _ hY))), hD, hXY, prob_compl_eq_one_sub hmD,
      noiseLaw_divides hd hdb, noiseLaw_bornAt_compl hd hdb n,
      noiseLaw_bornAt_compl hd hdb n, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hq0,
      ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hq0,
      ← ENNReal.ofReal_add hq1 (by positivity), extSeq]
    have hbd : 0 < b + d := by linarith
    have h1q : 1 - b / (b + d) = d / (b + d) := by
      rw [eq_div_iff hbd.ne', sub_mul, div_mul_cancel₀ _ hbd.ne']
      ring
    rw [h1q]
    congr 1
    ring

private theorem noiseLaw_imm_compl (hd : 0 ≤ d) (hdb : d < b) (c : Cell) :
    noiseLaw 0 (Imm b d c)ᶜ = ENNReal.ofReal (d / b) := by
  have hU : (Imm b d c)ᶜ = ⋃ n, (BornAt b d n c)ᶜ := by rw [imm_eq_iInter, Set.compl_iInter]
  have hmono : Monotone fun n ↦ (BornAt b d n c)ᶜ :=
    monotone_nat_of_le_succ fun n ↦ Set.compl_subset_compl.2 (bornAt_succ_subset b d n c)
  have h1 := tendsto_measure_iUnion_atTop (μ := noiseLaw 0) hmono
  rw [← hU] at h1
  have h2 : Tendsto (fun n ↦ noiseLaw 0 (BornAt b d n c)ᶜ) atTop
      (𝓝 (ENNReal.ofReal (d / b))) := by
    simp_rw [noiseLaw_bornAt_compl hd hdb]
    exact ENNReal.tendsto_ofReal (tendsto_extSeq hd hdb)
  exact tendsto_nhds_unique h1 h2

private theorem noiseLaw_imm (hd : 0 ≤ d) (hdb : d < b) (c : Cell) :
    noiseLaw 0 (Imm b d c) = ENNReal.ofReal ((b - d) / b) := by
  have hb : 0 < b := by linarith
  have h := prob_compl_eq_one_sub (μ := noiseLaw 0) (measurableSet_imm b d c).compl
  rw [compl_compl, noiseLaw_imm_compl hd hdb c] at h
  rw [h, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (div_nonneg hd hb.le)]
  congr 1
  field_simp

end Extinction

/-! ### No explosion -/

section NonExplosion

variable {b d : ℝ}

/-- The daughter-choice lists of length `n`. -/
private def lists : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (lists n).image (List.cons false) ∪ (lists n).image (List.cons true)

private theorem mem_lists : ∀ {n : ℕ} {r : List Bool}, r ∈ lists n ↔ r.length = n
  | 0, r => by simp [lists]
  | n + 1, r => by
    cases r with
    | nil => simp [lists]
    | cons x r => cases x <;> simp [lists, mem_lists]

private theorem card_lists : ∀ n : ℕ, (lists n).card ≤ 2 ^ n
  | 0 => by simp [lists]
  | n + 1 => by
    have h := card_lists n
    rw [lists, pow_succ]
    calc _ ≤ ((lists n).image (List.cons false)).card + ((lists n).image (List.cons true)).card :=
          Finset.card_union_le _ _
      _ ≤ (lists n).card + (lists n).card := add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 2 ^ n * 2 := by omega

private def gSet : Set I := {u | (u : ℝ) = 0 ∨ 3 / 4 < (u : ℝ)}

private theorem measurableSet_gSet : MeasurableSet gSet :=
  (measurableSet_eq_fun measurable_subtype_coe measurable_const).union
    (measurableSet_lt measurable_const measurable_subtype_coe)

/-- A bound for `U⁸` with a small mean. -/
private noncomputable def gFun (u : I) : ℝ≥0∞ := gSet.indicator 1 u + ENNReal.ofReal (1 / 8)

private theorem measurable_gFun : Measurable gFun :=
  (measurable_one.indicator measurableSet_gSet).add measurable_const

private theorem lintegral_gFun : ∫⁻ u, gFun u ≤ ENNReal.ofReal (3 / 8) := by
  have hx : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [show gFun = fun u ↦ gSet.indicator 1 u + ENNReal.ofReal (1 / 8) from rfl,
    lintegral_add_right _ measurable_const, lintegral_indicator_one measurableSet_gSet,
    lintegral_const, measure_univ, mul_one]
  have hsub : gSet ⊆ {0} ∪ Set.Ioi (⟨3 / 4, hx⟩ : I) := by
    rintro u (h | h)
    · exact Or.inl (Subtype.ext (by simp [h]))
    · exact Or.inr (by simpa [Set.mem_Ioi, ← Subtype.coe_lt_coe] using h)
  have h1 : volume gSet ≤ ENNReal.ofReal (1 / 4) := by
    calc volume gSet ≤ volume ({0} ∪ Set.Ioi (⟨3 / 4, hx⟩ : I)) := measure_mono hsub
      _ ≤ volume ({0} : Set I) + volume (Set.Ioi (⟨3 / 4, hx⟩ : I)) := measure_union_le _ _
      _ = ENNReal.ofReal (1 / 4) := by
        rw [measure_singleton, zero_add, unitInterval.volume_Ioi]
        norm_num
  calc volume gSet + ENNReal.ofReal (1 / 8) ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 8) :=
        add_le_add_left h1 _
    _ = ENNReal.ofReal (3 / 8) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

private theorem ofReal_exp_le_gFun (hbd : 0 < b + d) (ω : Noise) (c : Cell) :
    ENNReal.ofReal (Real.exp (-(8 * (b + d)) * lifetime b d ω c)) ≤
      gFun (coord (c, false) ω) := by
  set u : I := coord (c, false) ω with hu
  have hlt : lifetime b d ω c = -Real.log (u : ℝ) / (b + d) := rfl
  have hl : -(8 * (b + d)) * lifetime b d ω c = 8 * Real.log (u : ℝ) := by
    calc -(8 * (b + d)) * lifetime b d ω c
        = 8 * Real.log (u : ℝ) * ((b + d) / (b + d)) := by rw [hlt]; ring
      _ = 8 * Real.log (u : ℝ) := by rw [div_self hbd.ne', mul_one]
  rw [hl]
  by_cases hg : u ∈ gSet
  · have : Real.exp (8 * Real.log u) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [Real.log_nonpos u.2.1 u.2.2])
    calc ENNReal.ofReal _ ≤ 1 := ENNReal.ofReal_le_one.2 this
      _ ≤ gFun u := by
        rw [gFun, Set.indicator_of_mem hg]
        exact le_self_add
  · have hg' : ¬((u : ℝ) = 0 ∨ 3 / 4 < (u : ℝ)) := hg
    push Not at hg'
    have hpos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hg'.1)
    have : Real.exp (8 * Real.log u) ≤ 1 / 8 := by
      rw [show (8 : ℝ) * Real.log u = ((8 : ℕ) : ℝ) * Real.log u by norm_num, Real.exp_nat_mul,
        Real.exp_log hpos]
      calc (u : ℝ) ^ 8 ≤ (3 / 4) ^ 8 := by gcongr; exact hg'.2
        _ ≤ 1 / 8 := by norm_num
    calc ENNReal.ofReal _ ≤ ENNReal.ofReal (1 / 8) := ENNReal.ofReal_le_ofReal this
      _ ≤ gFun u := le_add_self

/-- The clock coordinates of the strict ancestors of the cell `(0, r)`. -/
private def UAnc (r : List Bool) : Set (Cell × Bool) :=
  {j | j.2 = false ∧ j.1.1 = 0 ∧ j.1.2 <:+ r ∧ j.1.2.length < r.length}

/-- The product of `gFun` over the clock coordinates of the strict ancestors of `(0, r)`. -/
private noncomputable def gam (ω : Noise) : List Bool → ℝ≥0∞
  | [] => 1
  | _ :: r => gam ω r * gFun (coord ((0, r), false) ω)

private theorem measurable_gam_mT : ∀ r : List Bool, Measurable[mT (UAnc r)] fun ω ↦ gam ω r
  | [] => measurable_const
  | x :: r => by
    have hsub : UAnc r ⊆ UAnc (x :: r) := fun j ⟨h1, h2, h3, h4⟩ ↦
      ⟨h1, h2, h3.trans (List.suffix_cons x r), by simp; omega⟩
    have hmem : ((0, r), false) ∈ UAnc (x :: r) := ⟨rfl, rfl, List.suffix_cons x r, by simp⟩
    exact ((measurable_gam_mT r).mono (mT_mono hsub) le_rfl).mul
      (measurable_gFun.comp (measurable_coord_mT hmem))

private theorem lintegral_gam : ∀ r : List Bool,
    ∫⁻ ω, gam ω r ∂noiseLaw 0 = (∫⁻ u, gFun u) ^ r.length
  | [] => by simp [gam]
  | x :: r => by
    have hdisj : Disjoint (UAnc r) {((0, r), false)} := by
      rw [Set.disjoint_singleton_right]
      rintro ⟨-, -, -, h⟩
      exact lt_irrefl _ h
    have h := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      (mT_le _) (mT_le _) (indep_mT 0 hdisj) (measurable_gam_mT r)
      (measurable_gFun.comp (measurable_coord_mT (Set.mem_singleton ((0, r), false))))
    simp only [Function.comp_apply] at h
    simp only [gam]
    rw [h, lintegral_gam r, ← lintegral_map measurable_gFun (measurable_coord _), map_coord,
      List.length_cons, pow_succ]

private theorem ofReal_exp_birthTime_le (hbd : 0 < b + d) (ω : Noise) : ∀ r : List Bool,
    ENNReal.ofReal (Real.exp (-(8 * (b + d)) * birthTime b d ω 0 r)) ≤ gam ω r
  | [] => by simp [birthTime, gam]
  | x :: r => by
    rw [birthTime, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, gam]
    exact mul_le_mul' (ofReal_exp_birthTime_le hbd ω r) (ofReal_exp_le_gFun hbd ω (0, r))

private theorem noiseLaw_birthTime_le (hbd : 0 < b + d) (T : ℝ) (r : List Bool) :
    noiseLaw 0 {ω | birthTime b d ω 0 r ≤ T} ≤
      ENNReal.ofReal (Real.exp (8 * (b + d) * T)) * ENNReal.ofReal (3 / 8) ^ r.length := by
  have hmeas : MeasurableSet {ω | birthTime b d ω 0 r ≤ T} :=
    mT_le Set.univ _ (measurableSet_le (measurable_birthTime_mT b d 0 r fun _ _ _ ↦ trivial)
      measurable_const)
  calc noiseLaw 0 {ω | birthTime b d ω 0 r ≤ T}
      = ∫⁻ ω, {ω | birthTime b d ω 0 r ≤ T}.indicator 1 ω ∂noiseLaw 0 :=
        (lintegral_indicator_one hmeas).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (8 * (b + d) * T)) * gam ω r ∂noiseLaw 0 := by
        refine lintegral_mono fun ω ↦ ?_
        by_cases hω : ω ∈ {ω | birthTime b d ω 0 r ≤ T}
        · have hB : birthTime b d ω 0 r ≤ T := hω
          rw [Set.indicator_of_mem hω, Pi.one_apply]
          calc (1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp (8 * (b + d) * T)) *
                ENNReal.ofReal (Real.exp (-(8 * (b + d)) * T)) := by
                rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
                  show 8 * (b + d) * T + -(8 * (b + d)) * T = 0 by ring, Real.exp_zero,
                  ENNReal.ofReal_one]
            _ ≤ _ := by
                refine mul_le_mul' le_rfl ?_
                refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
                  (ofReal_exp_birthTime_le hbd ω r)
                nlinarith
        · rw [Set.indicator_of_notMem hω]
          exact zero_le
    _ = ENNReal.ofReal (Real.exp (8 * (b + d) * T)) * (∫⁻ u, gFun u) ^ r.length := by
        rw [lintegral_const_mul _ ((measurable_gam_mT r).mono (mT_le _) le_rfl), lintegral_gam]
    _ ≤ _ := by
        gcongr
        exact lintegral_gFun

private theorem noiseLaw_nonExpl_compl (hbd : 0 < b + d) : noiseLaw 0 (NonExpl b d)ᶜ = 0 := by
  have hsub : (NonExpl b d)ᶜ ⊆
      ⋃ T : ℕ, ⋂ n : ℕ, ⋃ r ∈ lists n, {ω | birthTime b d ω 0 r ≤ (T : ℝ)} := by
    intro ω hω
    have h : ¬∀ T : ℕ, ∃ n : ℕ, ∀ r : List Bool, r.length = n → IsBorn 1 b d ω 0 r →
        (T : ℝ) < birthTime b d ω 0 r := hω
    push Not at h
    obtain ⟨T, hT⟩ := h
    refine Set.mem_iUnion.2 ⟨T, Set.mem_iInter.2 fun n ↦ ?_⟩
    obtain ⟨r, hr, -, hle⟩ := hT n
    exact Set.mem_biUnion (mem_lists.2 hr) hle
  refine measure_mono_null hsub (measure_iUnion_null fun T ↦ ?_)
  set C := ENNReal.ofReal (Real.exp (8 * (b + d) * T))
  have hρ : ENNReal.ofReal (3 / 4) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)
  have hlim := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hρ)
    (Or.inr ENNReal.ofReal_ne_top : (0 : ℝ≥0∞) ≠ 0 ∨ C ≠ ⊤)
  rw [mul_zero] at hlim
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (3 / 8) = ENNReal.ofReal (3 / 4) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  refine le_antisymm (ge_of_tendsto' hlim fun n ↦ ?_) zero_le
  calc noiseLaw 0 (⋂ n, ⋃ r ∈ lists n, {ω | birthTime b d ω 0 r ≤ (T : ℝ)})
      ≤ noiseLaw 0 (⋃ r ∈ lists n, {ω | birthTime b d ω 0 r ≤ (T : ℝ)}) :=
        measure_mono (Set.iInter_subset _ n)
    _ ≤ ∑ r ∈ lists n, noiseLaw 0 {ω | birthTime b d ω 0 r ≤ (T : ℝ)} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _r ∈ lists n, C * ENNReal.ofReal (3 / 8) ^ n := Finset.sum_le_sum fun r hr ↦ by
        have := noiseLaw_birthTime_le hbd (T : ℝ) r
        rwa [mem_lists.1 hr] at this
    _ = (lists n).card * (C * ENNReal.ofReal (3 / 8) ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ n * (C * ENNReal.ofReal (3 / 8) ^ n) := by
        gcongr
        exact_mod_cast card_lists n
    _ = C * ENNReal.ofReal (3 / 4) ^ n := by
        rw [← h2, mul_pow]
        ring

end NonExplosion

/-! ### The families of the cells alive at a time -/

section Binomial

variable {b d : ℝ}

private theorem noiseLaw_iInter_imm_compl (hd : 0 ≤ d) (hdb : d < b) {S : Finset Cell}
    (hS : Antichain S) : ∀ T ⊆ S,
      noiseLaw 0 (⋂ c ∈ T, (Imm b d c)ᶜ) = ENNReal.ofReal (d / b) ^ T.card := by
  classical
  intro T
  refine Finset.induction_on T (fun _ ↦ by simp) ?_
  intro c T hc ih hT
  have hcS := hT (Finset.mem_insert_self c T)
  have hTS : T ⊆ S := (Finset.subset_insert c T).trans hT
  have hdisj : Disjoint (Sub c) (SubS T) := by
    rw [SubS, Set.disjoint_iUnion₂_right]
    intro c' hc'
    have hne : c ≠ c' := fun h ↦ hc (h ▸ hc')
    exact disjoint_sub (fun h ↦ hne (hS c hcS c' (hTS hc') h))
      (fun h ↦ hne (hS c' (hTS hc') c hcS h).symm)
  have hmeas : MeasurableSet[mT (SubS T)] (⋂ c' ∈ T, (Imm b d c')ᶜ) :=
    Finset.measurableSet_biInter T fun c' hc' ↦
      mT_mono (sub_subset_subS hc') _ (measurableSet_imm_mT b d c').compl
  rw [Finset.set_biInter_insert, measure_inter_mT 0 hdisj (measurableSet_imm_mT b d c).compl hmeas,
    noiseLaw_imm_compl hd hdb, ih hTS, Finset.card_insert_of_notMem hc, pow_succ']

/-- The number of cells of `S` whose families never die out. -/
private noncomputable def immCount (b d : ℝ) (S : Finset Cell) : Noise → ℝ :=
  ∑ c ∈ S, (Imm b d c).indicator 1

/-- For nonempty `S`, the fraction of the cells of `S` with an infinite line of descent deviates
from `(b - d) / b` by more than `ε`. -/
private def Dev (b d ε : ℝ) (S : Finset Cell) : Set Noise :=
  {ω | ε * S.card < |immCount b d S ω - (b - d) / b * S.card|}

private theorem measurableSet_dev_mT (b d ε : ℝ) (S : Finset Cell) :
    MeasurableSet[mT (SubS S)] (Dev b d ε S) := by
  have hfun : immCount b d S = fun ω ↦ ∑ c ∈ S, (Imm b d c).indicator (1 : Noise → ℝ) ω := by
    funext ω
    simp [immCount, Finset.sum_apply]
  have hX : Measurable[mT (SubS S)] (immCount b d S) := by
    rw [hfun]
    exact Finset.measurable_sum S fun c hc ↦ (measurable_const (a := (1 : ℝ))).indicator
      (mT_mono (sub_subset_subS hc) _ (measurableSet_imm_mT b d c))
  exact measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (hX.sub measurable_const))

private theorem noiseLaw_dev_le (hd : 0 ≤ d) (hdb : d < b) {ε : ℝ} (hε : 0 < ε)
    {S : Finset Cell} (hS : Antichain S) (hne : S.Nonempty) :
    noiseLaw 0 (Dev b d ε S) ≤
      ENNReal.ofReal ((b - d) / b * (1 - (b - d) / b) / ε ^ 2 / S.card) := by
  set p := (b - d) / b with hp
  have hb : 0 < b := by linarith
  have hp_eq : ∀ c, (noiseLaw 0).real (Imm b d c) = p := fun c ↦ by
    rw [measureReal_def, noiseLaw_imm hd hdb,
      ENNReal.toReal_ofReal (div_nonneg (by linarith) hb.le)]
  have hmem : ∀ c, MemLp ((Imm b d c).indicator (1 : Noise → ℝ)) 2 (noiseLaw 0) := fun c ↦
    (memLp_const (1 : ℝ)).indicator (measurableSet_imm b d c).nullMeasurableSet
  have hvar : ∀ c, variance ((Imm b d c).indicator (1 : Noise → ℝ)) (noiseLaw 0) = p * (1 - p) :=
    fun c ↦ by
      rw [variance_eq_sub (hmem c)]
      have hsq : ((Imm b d c).indicator (1 : Noise → ℝ)) ^ 2 = (Imm b d c).indicator 1 := by
        funext ω
        by_cases h : ω ∈ Imm b d c <;> simp [h]
      rw [hsq, integral_indicator_one (measurableSet_imm b d c), hp_eq]
      ring
  have hindep : Set.Pairwise ↑S fun c c' ↦
      IndepFun ((Imm b d c).indicator (1 : Noise → ℝ)) ((Imm b d c').indicator (1 : Noise → ℝ))
        (noiseLaw 0) := by
    intro c hc c' hc' hne
    have hd1 : Disjoint (Sub c) (Sub c') := disjoint_sub (fun h ↦ hne (hS c hc c' hc' h))
      (fun h ↦ hne (hS c' hc' c hc h).symm)
    have hm : ∀ c, Measurable[mT (Sub c)] ((Imm b d c).indicator (1 : Noise → ℝ)) := fun c ↦
      (measurable_const (a := (1 : ℝ))).indicator (measurableSet_imm_mT b d c)
    rw [IndepFun_iff]
    intro t1 t2 h1 h2
    exact measure_inter_mT 0 hd1 (measurable_iff_comap_le.1 (hm c) t1 h1)
      (measurable_iff_comap_le.1 (hm c') t2 h2)
  have hX : MemLp (immCount b d S) 2 (noiseLaw 0) := memLp_finsetSum' S fun c _ ↦ hmem c
  have hmean : (noiseLaw 0)[immCount b d S] = p * S.card := by
    simp only [immCount, Finset.sum_apply]
    rw [integral_finsetSum S fun c _ ↦ (hmem c).integrable one_le_two]
    simp_rw [integral_indicator_one (measurableSet_imm b d _), hp_eq]
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hvarS : variance (immCount b d S) (noiseLaw 0) = S.card * (p * (1 - p)) := by
    rw [immCount, IndepFun.variance_sum (fun c _ ↦ hmem c) hindep]
    simp_rw [hvar]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  calc noiseLaw 0 (Dev b d ε S)
      ≤ noiseLaw 0 {ω | ε * S.card ≤ |immCount b d S ω - (noiseLaw 0)[immCount b d S]|} := by
        refine measure_mono fun ω hω ↦ ?_
        have h : ε * S.card < |immCount b d S ω - p * S.card| := hω
        change ε * S.card ≤ |immCount b d S ω - (noiseLaw 0)[immCount b d S]|
        rw [hmean]
        exact h.le
    _ ≤ ENNReal.ofReal (variance (immCount b d S) (noiseLaw 0) / (ε * S.card) ^ 2) :=
        meas_ge_le_variance_div_sq hX (by positivity)
    _ = _ := by
        rw [hvarS]
        congr 1
        field_simp

/-- Some cell lives beyond time `t`, but the population dies out. -/
private def LateDeath (b d t : ℝ) : Set Noise :=
  {ω | (∃ c : Cell, IsBorn 1 b d ω c.1 c.2 ∧ t < birthTime b d ω c.1 c.2 + lifetime b d ω c) ∧
    ∃ T : ℕ, ∀ c : Cell, IsBorn 1 b d ω c.1 c.2 →
      birthTime b d ω c.1 c.2 + lifetime b d ω c ≤ T}

private theorem measurableSet_lateDeath (b d t : ℝ) : MeasurableSet (LateDeath b d t) := by
  have hborn : ∀ c : Cell, MeasurableSet {ω | IsBorn 1 b d ω c.1 c.2} := fun c ↦
    mT_le Set.univ _ (measurableSet_isBorn_mT 1 b d c.1 c.2 fun _ _ _ ↦ trivial)
  have hdeath : ∀ c : Cell, Measurable fun ω ↦ birthTime b d ω c.1 c.2 + lifetime b d ω c :=
    fun c ↦ ((measurable_birthTime_mT b d (T := Set.univ) c.1 c.2 fun _ _ _ ↦ trivial).add
      (measurable_lifetime_mT b d (T := Set.univ) (c := c) trivial)).mono (mT_le _) le_rfl
  have : LateDeath b d t = (⋃ c : Cell, {ω | IsBorn 1 b d ω c.1 c.2} ∩
      {ω | t < birthTime b d ω c.1 c.2 + lifetime b d ω c}) ∩
      ⋃ T : ℕ, ⋂ c : Cell, ({ω | IsBorn 1 b d ω c.1 c.2}ᶜ ∪
        {ω | birthTime b d ω c.1 c.2 + lifetime b d ω c ≤ T}) := by
    ext ω
    simp only [LateDeath, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff, Set.mem_ofPred_eq, imp_iff_not_or]
  rw [this]
  exact (MeasurableSet.iUnion fun c ↦ (hborn c).inter
    (measurableSet_lt measurable_const (hdeath c))).inter (MeasurableSet.iUnion fun T ↦
      MeasurableSet.iInter fun c ↦ (hborn c).compl.union (measurableSet_le (hdeath c)
        measurable_const))

private theorem tendsto_lateDeath (b d : ℝ) :
    Tendsto (fun t ↦ noiseLaw 0 (LateDeath b d t)) atTop (𝓝 0) := by
  have hanti : Antitone (LateDeath b d) := fun t t' htt' ω ⟨⟨c, hc, hlt⟩, hT⟩ ↦
    ⟨⟨c, hc, lt_of_le_of_lt htt' hlt⟩, hT⟩
  have hempty : ⋂ t, LateDeath b d t = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun ω hω ↦ ?_
    rw [Set.mem_iInter] at hω
    obtain ⟨-, T, hT⟩ := hω 0
    obtain ⟨⟨c, hc, hlt⟩, -⟩ := hω (T : ℝ)
    exact absurd (hT c hc) (not_le.2 hlt)
  have h := tendsto_measure_iInter_atTop (μ := noiseLaw 0)
    (fun t ↦ (measurableSet_lateDeath b d t).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rwa [hempty, measure_empty] at h

private theorem aliveEq_inter_subset_lateDeath (hbd : 0 < b + d) {t : ℝ} (ht : 0 ≤ t)
    {S : Finset Cell} (hne : S.Nonempty) :
    AliveEq b d t S ∩ (⋂ c ∈ S, (Imm b d c)ᶜ) ⊆ LateDeath b d t := by
  rintro ω ⟨hω, hI⟩
  have halive : ∀ c, IsAlive 1 b d ω t c ↔ c ∈ S := fun c ↦ by
    have : c ∈ {c | IsAlive 1 b d ω t c} ↔ c ∈ (S : Set Cell) := by rw [hω]
    exact this
  rw [Set.mem_iInter₂] at hI
  have hT : ∀ c ∈ S, ∃ T : ℝ, ∀ r, RelBorn b d ω c r →
      birthTime b d ω c.1 (r ++ c.2) + lifetime b d ω (c.1, r ++ c.2) ≤ T := by
    intro c hc
    have h' : ¬∀ n : ℕ, ∃ r : List Bool, r.length = n ∧ RelBorn b d ω c r := hI c hc
    push Not at h'
    obtain ⟨n, hn⟩ := h'
    exact exists_death_bound hbd n c hn
  choose! Tf hTf using hT
  set M := t + ∑ c ∈ S, |Tf c| with hMdef
  have hM : ∀ c ∈ S, Tf c ≤ M := fun c hc ↦ (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun c ↦ |Tf c|) (fun _ _ ↦ abs_nonneg _) hc).trans
      (le_add_of_nonneg_left ht))
  have htM : t ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  obtain ⟨c₀, hc₀⟩ := hne
  have ha₀ := (halive c₀).2 hc₀
  refine ⟨⟨c₀, ha₀.1.1, ha₀.2⟩, ⌈M⌉₊, fun e he ↦ le_trans ?_ (Nat.le_ceil M)⟩
  obtain ⟨e1, e2⟩ := e
  by_cases hde : birthTime b d ω e1 e2 + lifetime b d ω (e1, e2) ≤ t
  · exact hde.trans htM
  · obtain ⟨r', ⟨l, hl⟩, ha⟩ := exists_isAlive_anc hbd ht he (not_le.1 hde)
    have hS' := (halive _).1 ha
    simp only at hl
    subst hl
    have hrel : RelBorn b d ω (e1, r') l := ((isBorn_append_iff e1 r' l).1 he).2
    exact (hTf _ hS' l hrel).trans (hM _ hS')

end Binomial

/-! ### The deviation event -/

section Deviation

variable {b d : ℝ}

private theorem dev_empty (b d ε : ℝ) : Dev b d ε ∅ = ∅ := by
  ext ω
  simp [Dev, immCount]

private theorem noiseLaw_aliveEq_dev_le (hd : 0 ≤ d) (hdb : d < b) {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (S : Finset Cell) : noiseLaw 0 (AliveEq b d t S ∩ Dev b d ε S) ≤ noiseLaw 0 (AliveEq b d t S) *
      ENNReal.ofReal ((b - d) / b * (1 - (b - d) / b) / ε ^ 2 / S.card) := by
  have hbd : 0 < b + d := by linarith
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [dev_empty]
  by_cases hS : Antichain S
  · rw [noiseLaw_aliveEq_inter hbd t S (measurableSet_dev_mT b d ε S)]
    exact mul_le_mul' le_rfl (noiseLaw_dev_le hd hdb hε hS hne)
  · simp [aliveEq_eq_empty hbd t hS]

private theorem noiseLaw_aliveEq_mul (hd : 0 ≤ d) (hdb : d < b) (t : ℝ) {S : Finset Cell}
    (hS : Antichain S) : noiseLaw 0 (AliveEq b d t S) * ENNReal.ofReal (d / b) ^ S.card =
      noiseLaw 0 (AliveEq b d t S ∩ ⋂ c ∈ S, (Imm b d c)ᶜ) := by
  have hbd : 0 < b + d := by linarith
  have hmeas : MeasurableSet[mT (SubS S)] (⋂ c ∈ S, (Imm b d c)ᶜ) :=
    Finset.measurableSet_biInter S fun c hc ↦
      mT_mono (sub_subset_subS hc) _ (measurableSet_imm_mT b d c).compl
  rw [noiseLaw_aliveEq_inter hbd t S hmeas, noiseLaw_iInter_imm_compl hd hdb hS S subset_rfl]

private theorem pairwise_disjoint_aliveEq (b d t : ℝ) :
    Pairwise (Function.onFun Disjoint fun S : Finset Cell ↦ AliveEq b d t S) := by
  intro S S' hne
  refine Set.disjoint_left.2 fun ω h1 h2 ↦ hne ?_
  have h : (S : Set Cell) = S' := by
    have h1' : {c | IsAlive 1 b d ω t c} = ↑S := h1
    have h2' : {c | IsAlive 1 b d ω t c} = ↑S' := h2
    rw [← h1', ← h2']
  exact_mod_cast h

private theorem tendsto_noiseLaw_bad (hd : 0 ≤ d) (hdb : d < b) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t ↦ noiseLaw 0 (⋃ S : Finset Cell, AliveEq b d t S ∩ Dev b d ε S)) atTop
      (𝓝 0) := by
  have hb : 0 < b := by linarith
  have hbd : 0 < b + d := by linarith
  set κ := (b - d) / b * (1 - (b - d) / b) / ε ^ 2 with hκ
  rcases hd.eq_or_lt with hd0 | hd0
  · subst hd0
    have hκ0 : κ = 0 := by rw [hκ, sub_zero, div_self hb.ne', sub_self, mul_zero, zero_div]
    have h0 : ∀ t, noiseLaw 0 (⋃ S : Finset Cell, AliveEq b 0 t S ∩ Dev b 0 ε S) = 0 :=
      fun t ↦ le_antisymm ((measure_iUnion_le _).trans ((tsum_le_tsum fun S ↦
        noiseLaw_aliveEq_dev_le hd hdb hε t S).trans (by simp [div_self hb.ne']))) zero_le
    simp only [h0]
    exact tendsto_const_nhds
  have hκ0 : 0 ≤ κ := by
    have hp1 : (b - d) / b ≤ 1 := (div_le_one hb).2 (by linarith)
    have hp0 : 0 ≤ (b - d) / b := div_nonneg (by linarith) hb.le
    rw [hκ]
    exact div_nonneg (mul_nonneg hp0 (by linarith)) (by positivity)
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  have hlimM : Tendsto (fun M : ℕ ↦ ENNReal.ofReal (κ / M)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat κ)
  obtain ⟨M, hM, hM1⟩ :=
    ((hlimM.eventually (Iio_mem_nhds hδ2)).and (eventually_ge_atTop 1)).exists
  set C := ENNReal.ofReal ((b / d) ^ M) with hC
  have hlimL := ENNReal.Tendsto.const_mul (tendsto_lateDeath b d)
    (Or.inr ENNReal.ofReal_ne_top : (0 : ℝ≥0∞) ≠ 0 ∨ C ≠ ⊤)
  rw [mul_zero] at hlimL
  filter_upwards [hlimL.eventually (Iio_mem_nhds hδ2), eventually_ge_atTop 0] with t hL ht
  set K : Finset Cell → Set Noise := fun S ↦
    if S.Nonempty then AliveEq b d t S ∩ ⋂ c ∈ S, (Imm b d c)ᶜ else ∅ with hK
  have hKm : ∀ S, MeasurableSet (K S) := fun S ↦ by
    simp only [hK]
    split_ifs
    · exact (measurableSet_aliveEq hbd t S).inter (Finset.measurableSet_biInter S fun c _ ↦
        (measurableSet_imm b d c).compl)
    · exact MeasurableSet.empty
  have hKsub : ∀ S, K S ⊆ AliveEq b d t S := fun S ↦ by
    simp only [hK]
    split_ifs
    · exact Set.inter_subset_left
    · exact Set.empty_subset _
  have hterm : ∀ S : Finset Cell, noiseLaw 0 (AliveEq b d t S ∩ Dev b d ε S) ≤
      C * noiseLaw 0 (K S) + ENNReal.ofReal (κ / M) * noiseLaw 0 (AliveEq b d t S) := by
    intro S
    by_cases hMS : M < S.card
    · refine le_add_left ((noiseLaw_aliveEq_dev_le hd hdb hε t S).trans ?_)
      rw [mul_comm]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      exact div_le_div_of_nonneg_left hκ0 (Nat.cast_pos.2 hM1) (by exact_mod_cast hMS.le)
    · rcases S.eq_empty_or_nonempty with rfl | hne
      · simp [dev_empty]
      by_cases hS : Antichain S
      · refine le_add_right ?_
        have hk : S.card ≤ M := not_lt.1 hMS
        have hreal : 1 ≤ (b / d) ^ M * (d / b) ^ S.card := by
          rw [← pow_sub_mul_pow (b / d) hk, mul_assoc, ← mul_pow,
            show b / d * (d / b) = 1 by field_simp, one_pow, mul_one]
          exact one_le_pow₀ ((one_le_div hd0).2 hdb.le)
        have hone : 1 ≤ C * ENNReal.ofReal (d / b) ^ S.card := by
          rw [hC, ← ENNReal.ofReal_pow (div_nonneg hd hb.le),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hreal
        calc noiseLaw 0 (AliveEq b d t S ∩ Dev b d ε S) ≤ noiseLaw 0 (AliveEq b d t S) :=
              measure_mono Set.inter_subset_left
          _ = 1 * noiseLaw 0 (AliveEq b d t S) := (one_mul _).symm
          _ ≤ C * ENNReal.ofReal (d / b) ^ S.card * noiseLaw 0 (AliveEq b d t S) :=
              mul_le_mul' hone le_rfl
          _ = C * noiseLaw 0 (K S) := by
              rw [mul_assoc, mul_comm (ENNReal.ofReal (d / b) ^ S.card),
                noiseLaw_aliveEq_mul hd hdb t hS]
              simp only [hK, hne, ↓reduceIte]
      · simp [aliveEq_eq_empty hbd t hS]
  have hKdisj : Pairwise (Function.onFun Disjoint K) := fun S S' hne ↦
    ((pairwise_disjoint_aliveEq b d t hne).mono (hKsub S) (hKsub S'))
  have hKL : (⋃ S, K S) ⊆ LateDeath b d t := by
    refine Set.iUnion_subset fun S ↦ ?_
    simp only [hK]
    split_ifs with hne
    · exact aliveEq_inter_subset_lateDeath hbd ht hne
    · exact Set.empty_subset _
  calc noiseLaw 0 (⋃ S : Finset Cell, AliveEq b d t S ∩ Dev b d ε S)
      ≤ ∑' S : Finset Cell, noiseLaw 0 (AliveEq b d t S ∩ Dev b d ε S) := measure_iUnion_le _
    _ ≤ ∑' S : Finset Cell,
        (C * noiseLaw 0 (K S) + ENNReal.ofReal (κ / M) * noiseLaw 0 (AliveEq b d t S)) :=
        tsum_le_tsum hterm
    _ = C * noiseLaw 0 (⋃ S, K S) +
        ENNReal.ofReal (κ / M) * noiseLaw 0 (⋃ S, AliveEq b d t S) := by
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
          measure_iUnion hKdisj hKm,
          measure_iUnion (pairwise_disjoint_aliveEq b d t) (measurableSet_aliveEq hbd t)]
    _ ≤ C * noiseLaw 0 (LateDeath b d t) + ENNReal.ofReal (κ / M) * 1 :=
        add_le_add (mul_le_mul' le_rfl (measure_mono hKL)) (mul_le_mul' le_rfl prob_le_one)
    _ ≤ δ / 2 + δ / 2 := add_le_add (le_of_lt hL) (by rw [mul_one]; exact le_of_lt hM)
    _ = δ := ENNReal.add_halves δ

private theorem subset_bad (hd : 0 ≤ d) (hdb : d < b) {ε t : ℝ} :
    {ω | ε < |(immortalCount 1 b d t ω : ℝ) / popSize 1 b d t ω - (b - d) / b|} ∩
      Survives 1 b d t ∩ NonExpl b d ⊆ ⋃ S : Finset Cell, AliveEq b d t S ∩ Dev b d ε S := by
  classical
  have hbd : 0 < b + d := by linarith
  rintro ω ⟨⟨hA, c₀, hc₀⟩, hne⟩
  have hfin := finite_isAlive hbd (t := t) hne
  set S := hfin.toFinset with hSdef
  have hS : {c | IsAlive 1 b d ω t c} = ↑S := hfin.coe_toFinset.symm
  refine Set.mem_iUnion.2 ⟨S, hS, ?_⟩
  have hpop : popSize 1 b d t ω = S.card := by rw [popSize, hS, Set.ncard_coe_finset]
  have himm : immortalCount 1 b d t ω = (S.filter fun c ↦ ω ∈ Imm b d c).card := by
    rw [immortalCount, ← Set.ncard_coe_finset]
    congr 1
    ext c
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, hSdef, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨ha, hi⟩
      exact ⟨ha, mem_imm_of_forall hbd hi⟩
    · rintro ⟨ha, hi⟩
      exact ⟨ha, forall_of_mem_imm hbd ha hi hne⟩
  have hcount : immCount b d S ω = (S.filter fun c ↦ ω ∈ Imm b d c).card := by
    simp only [immCount, Finset.sum_apply, Set.indicator_apply, Pi.one_apply]
    rw [Finset.sum_boole]
  have hcard : (0 : ℝ) < S.card := by
    have : c₀ ∈ S := hfin.mem_toFinset.2 hc₀
    exact_mod_cast Finset.card_pos.2 ⟨c₀, this⟩
  have hA' : ε < |(immortalCount 1 b d t ω : ℝ) / popSize 1 b d t ω - (b - d) / b| := hA
  rw [himm, hpop] at hA'
  change ε * S.card < |immCount b d S ω - (b - d) / b * S.card|
  rw [hcount]
  calc ε * S.card < |((S.filter fun c ↦ ω ∈ Imm b d c).card : ℝ) / S.card - (b - d) / b| *
        S.card := mul_lt_mul_of_pos_right hA' hcard
    _ = |((S.filter fun c ↦ ω ∈ Imm b d c).card : ℝ) - (b - d) / b * S.card| := by
        rw [show ((S.filter fun c ↦ ω ∈ Imm b d c).card : ℝ) - (b - d) / b * S.card =
            (((S.filter fun c ↦ ω ∈ Imm b d c).card : ℝ) / S.card - (b - d) / b) * S.card by
          rw [sub_mul, div_mul_cancel₀ _ hcard.ne'], abs_mul, abs_of_pos hcard]

end Deviation

/-- **Fraction of cells with an infinite line of descent (Eq. (2)).** For the cell tree started
from one cell with division rate `b` and death rate `d`, `0 ≤ d < b`, under `noiseLaw 0`
conditioned on persistence (`Persists 1 b d`), and for every `ε > 0`: the conditional probability
that `|Y(t) / Z(t) - (b - d) / b| > ε`, where `Y(t)` (`immortalCount`) is the number of cells
alive at time `t` with an infinite line of descent and `Z(t)` (`popSize`) the number of cells
alive at time `t`, tends to `0` as `t → ∞`.

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 1.1, Eq. (2)
(`Y₀(t) / Z₀(t) → γ = λ₀ / a₀` in probability, here `a₀ = b`, `λ₀ = b - d`); N. O'Connell,
J. Appl. Probab. 30 (1993). -/
public theorem tendsto_immortalFraction {b d ε : ℝ} (hd : 0 ≤ d) (hdb : d < b)
    (hε : 0 < ε) :
    Tendsto (fun t ↦ (noiseLaw 0)[|Persists 1 b d]
      {ω | ε < |(immortalCount 1 b d t ω : ℝ) / popSize 1 b d t ω - (b - d) / b|})
      atTop (𝓝 0) := by
  have hbd : 0 < b + d := by linarith
  by_cases hP : noiseLaw 0 (Persists 1 b d) = 0
  · have h0 : (noiseLaw 0)[|Persists 1 b d] = 0 := by
      rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.2 hP, smul_zero]
    simp only [h0, FunLike.coe_zero, Pi.zero_apply]
    exact tendsto_const_nhds
  have hinv : (noiseLaw 0 (Persists 1 b d))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hP
  have hlim := ENNReal.Tendsto.const_mul (tendsto_noiseLaw_bad hd hdb hε) (Or.inr hinv)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  set B := ⋃ S : Finset Cell, AliveEq b d t S ∩ Dev b d ε S with hBdef
  have hBm : MeasurableSet B := MeasurableSet.iUnion fun S ↦
    (measurableSet_aliveEq hbd t S).inter (mT_le _ _ (measurableSet_dev_mT b d ε S))
  have hSurv : Survives 1 b d t = ⋃ c, {ω | IsAlive 1 b d ω t c} := by
    ext ω
    simp [Survives]
  have hSm : MeasurableSet (Survives 1 b d t)ᶜ := by
    rw [hSurv]
    exact (MeasurableSet.iUnion fun c ↦ measurableSet_isAlive 1 b d t c).compl
  have hsub : {ω | ε < |(immortalCount 1 b d t ω : ℝ) / popSize 1 b d t ω - (b - d) / b|} ⊆
      B ∪ (Survives 1 b d t)ᶜ ∪ (NonExpl b d)ᶜ := by
    intro ω hω
    by_cases h1 : ω ∈ Survives 1 b d t
    · by_cases h2 : ω ∈ NonExpl b d
      · exact Or.inl (Or.inl (subset_bad hd hdb ⟨⟨hω, h1⟩, h2⟩))
      · exact Or.inr h2
    · exact Or.inl (Or.inr h1)
  have h1 : (noiseLaw 0)[|Persists 1 b d] B ≤ (noiseLaw 0 (Persists 1 b d))⁻¹ * noiseLaw 0 B := by
    rw [cond_apply' hBm]
    exact mul_le_mul' le_rfl (measure_mono Set.inter_subset_right)
  have h2 : (noiseLaw 0)[|Persists 1 b d] (Survives 1 b d t)ᶜ = 0 := by
    rw [cond_apply' hSm, show Persists 1 b d ∩ (Survives 1 b d t)ᶜ = ∅ from
      Set.eq_empty_iff_forall_notMem.2 fun ω hω ↦ hω.2 (hω.1 t ht), measure_empty, mul_zero]
  have h3 : (noiseLaw 0)[|Persists 1 b d] (NonExpl b d)ᶜ = 0 := by
    refine le_antisymm ?_ zero_le
    rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul]
    calc _ ≤ (noiseLaw 0 (Persists 1 b d))⁻¹ * noiseLaw 0 (NonExpl b d)ᶜ :=
          mul_le_mul' le_rfl (Measure.le_iff'.1 Measure.restrict_le_self _)
      _ = 0 := by rw [noiseLaw_nonExpl_compl hbd, mul_zero]
  calc (noiseLaw 0)[|Persists 1 b d]
        {ω | ε < |(immortalCount 1 b d t ω : ℝ) / popSize 1 b d t ω - (b - d) / b|}
      ≤ (noiseLaw 0)[|Persists 1 b d] (B ∪ (Survives 1 b d t)ᶜ ∪ (NonExpl b d)ᶜ) :=
        measure_mono hsub
    _ ≤ (noiseLaw 0)[|Persists 1 b d] B + (noiseLaw 0)[|Persists 1 b d] (Survives 1 b d t)ᶜ +
        (noiseLaw 0)[|Persists 1 b d] (NonExpl b d)ᶜ :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ (noiseLaw 0 (Persists 1 b d))⁻¹ * noiseLaw 0 B := by
        rw [h2, h3, add_zero, add_zero]
        exact h1


end WantedExt.Biology.CancerGenomics.GrowingPopulationSFSWanted
