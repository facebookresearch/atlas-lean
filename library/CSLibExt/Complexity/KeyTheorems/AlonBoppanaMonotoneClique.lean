/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CSLibExt.Computability.Complexity.ACGateBridge
import CSLibExt.Computability.Complexity.RazborovMonotoneClique
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Alon–Boppana's monotone circuit lower bound for clique

For all sufficiently large `n`, well-formed monotone circuits computing `CLIQUE(n, s)` on
row-major adjacency bits, with `s = ⌊(n / (8 log₂ n))^(2/3)⌋`, require exponentially many
gates in `(n / log₂ n)^(1/3)`.

## References

* [N. Alon and R. B. Boppana, *The monotone circuit complexity of Boolean functions*
  (§3, Theorem 3.9)][alonBoppana1987monotone]
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.RazborovMonotoneClique

@[expose] public section

/-- **The clique function `CLIQUE(n, s)` on adjacency-matrix bits.** For a bitstring `x` read
as an `n × n` adjacency matrix in row-major order (positions beyond the end read as false),
the graph has a clique of size `s`: a set of `s` vertices among `0, …, n - 1` whose entries
`(a, b)` are true for all distinct `a, b` in it. `cliqueHolds n` is `cliqueOfSize n (n / 3)`. -/
def cliqueOfSize (n s : ℕ) (x : List Bool) : Prop :=
  ∃ S : Finset ℕ, S.card = s ∧ (∀ v ∈ S, v < n) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → x.getD (a * n + b) false = true

end

open Finset Approximation

variable {V : Type*} [DecidableEq V]

-- A list of witnesses for adjoining U. Their parts outside U are pairwise disjoint.
private def Implies (F : Finset (Finset V)) (r : ℕ) (U : Finset V) : Prop :=
  ∃ L : List (Finset V), L.length = r ∧ (∀ A ∈ L, A ∈ F) ∧ L.Pairwise (fun A B => A ∩ B ⊆ U)

-- No proper subset of a minimal term is implied.
private def Irredundant (F : Finset (Finset V)) (r : ℕ) : Prop :=
  ∀ W ∈ F, ∀ U ⊂ W, ¬ Implies F r U

private lemma irredundant_two {F : Finset (Finset V)} (hF : Irredundant F 2) : F.card ≤ 1 := by
  apply card_le_one.mpr
  intro A ha B hb
  have hi : Implies F 2 (A ∩ B) := ⟨[A, B], rfl, by simpa using And.intro ha hb, by simp⟩
  have left : A ∩ B = A := eq_of_le_of_not_lt inter_subset_left (fun h => hF A ha _ h hi)
  have right : A ∩ B = B := eq_of_le_of_not_lt inter_subset_right (fun h => hF B hb _ h hi)
  exact left.symm.trans right

private def fiber (F : Finset (Finset V)) (D T : Finset V) :=
  (F.filter (fun A => A ∩ D = T)).image (· \ D)

private lemma mem_fiber {F : Finset (Finset V)} {D T A : Finset V} (ha : A ∈ fiber F D T) :
    Disjoint A D ∧ A ∪ T ∈ F := by
  obtain ⟨B, hb, rfl⟩ := mem_image.mp ha
  obtain ⟨hb, rfl⟩ := mem_filter.mp hb
  simpa using And.intro (sdiff_disjoint (s := D) (t := B)) hb

private lemma fiber_irredundant {F : Finset (Finset V)} {D T : Finset V} {r : ℕ}
    (hD : D ∈ F) (hT : T ⊆ D) (h : Irredundant F (r + 1)) :
    Irredundant (fiber F D T) r := by
  intro W hw U hu
  rintro ⟨L, hl, hm, hp⟩
  have hW := mem_fiber hw
  have hstrict : U ∪ T ⊂ W ∪ T := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨union_subset_union_left hu.le, ?_⟩
    intro he
    apply hu.ne
    ext x
    have hdis (hx : x ∈ W) : x ∉ D := Finset.disjoint_left.mp hW.1 hx
    have hh := Finset.ext_iff.mp he x
    simp only [mem_union] at hh
    grind
  apply h (W ∪ T) hW.2 _ hstrict
  refine ⟨D :: L.map (· ∪ T), by simp [hl], ?_, ?_⟩
  · simpa using And.intro hD (fun A ha => (mem_fiber (hm A ha)).2)
  · rw [List.pairwise_cons, List.pairwise_map]
    constructor
    · simp only [List.forall_mem_map]
      intro A ha x hx
      obtain ⟨hxd, hx⟩ := mem_inter.mp hx
      exact (mem_union.mp hx).elim (fun hxa => False.elim
        (disjoint_left.mp (mem_fiber (hm A ha)).1 hxa hxd)) (mem_union_right _)
    · apply hp.imp
      intro A B hab x hx
      simp only [mem_inter, mem_union] at hx ⊢
      exact hx.1.elim (fun ha => hx.2.elim (fun hb => Or.inl (hab (mem_inter.mpr ⟨ha, hb⟩)))
        Or.inr) Or.inr

-- The minimal terms of width at most k have cardinality at most (r - 1)^k.
private lemma card_irredundant (p : ℕ) (k : ℕ) (F : Finset (Finset V))
    (hF : Irredundant F (p + 2)) (hk : ∀ W ∈ F, W.card ≤ k) : F.card ≤ (p + 1) ^ k := by
  induction p generalizing k F with
  | zero => simpa using irredundant_two hF
  | succ p ih =>
    obtain hem | ⟨D, hD⟩ := F.eq_empty_or_nonempty
    · simp [hem]
    have hd := hk D hD
    have bound (T : Finset V) (hT : T ∈ D.powerset) :
        (F.filter (fun A => A ∩ D = T)).card ≤
          (1 ^ T.card * (p + 1) ^ (D.card - T.card)) * (p + 2) ^ (k - D.card) := by
      have ht := mem_powerset.mp hT
      have htd := card_le_card ht
      have inj : Set.InjOn (· \ D) ↑(F.filter fun A => A ∩ D = T) := by
        intro A ha B hb he
        change A \ D = B \ D at he
        rw [← sdiff_union_inter A D, ← sdiff_union_inter B D, he,
          (mem_filter.mp ha).2, (mem_filter.mp hb).2]
      have hcount := ih (k - T.card) (fiber F D T) (fiber_irredundant hD ht hF) (by
        intro A ha
        obtain ⟨hdis, hA⟩ := mem_fiber ha
        have h := hk _ hA
        rw [card_union_of_disjoint (Finset.disjoint_of_subset_right ht hdis)] at h
        omega)
      rw [fiber, card_image_of_injOn inj] at hcount
      apply hcount.trans
      rw [show k - T.card = D.card - T.card + (k - D.card) by omega, pow_add, one_pow, one_mul]
      gcongr
      omega
    calc
      F.card = ∑ T ∈ D.powerset, (F.filter (fun A => A ∩ D = T)).card :=
        card_eq_sum_card_fiberwise (fun _ _ => mem_powerset.mpr inter_subset_right)
      _ ≤ _ := sum_le_sum bound
      _ = (p + 1 + 1) ^ k := by
        rw [← sum_mul, sum_pow_mul_eq_add_pow, show 1 + (p + 1) = p + 2 by omega,
          ← pow_add, Nat.add_sub_of_le hd]

open Classical in
private noncomputable def event {X : Type*} [Fintype X] (P : X → Prop) : Finset X :=
  univ.filter P

@[simp] private lemma mem_event {X : Type*} [Fintype X] {P : X → Prop} {x : X} :
    x ∈ event P ↔ P x := by classical simp [event]

private noncomputable def mass {X : Type*} [Fintype X] (P : X → Prop) : ℝ :=
  ((event P).card : ℝ) / Fintype.card X

private lemma mass_cover {X I : Type*} [Fintype X] (P : X → Prop) (s : Finset I)
    (E : I → X → Prop) (h : ∀ x, P x → ∃ i ∈ s, E i x) :
    mass P ≤ ∑ i ∈ s, mass (E i) := by
  classical
  have hs : event P ⊆ s.biUnion (fun i => event (E i)) := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := h x (mem_event.mp hx)
    exact mem_biUnion.mpr ⟨i, hi, mem_event.mpr hx⟩
  simp only [mass, ← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (card_le_card hs).trans card_biUnion_le

private lemma mass_agree {q : ℕ} [Fintype V] (hq : 0 < q) (u v : V) (hne : u ≠ v)
    (P : (V → Fin q) → Prop) (hP : ∀ c i, P c → P (Function.update c u i)) :
    mass (fun c => P c ∧ c u = c v) ≤ mass P / q := by
  classical
  let E := event (fun c : V → Fin q => P c ∧ c u = c v)
  let f (z : ↥E × Fin q) : ↥(event P) :=
    ⟨Function.update z.1.val u z.2, mem_event.mpr (hP _ _ (mem_event.mp z.1.property).1)⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨a, ha⟩, i⟩ ⟨⟨b, hb⟩, j⟩ he
    have heq := congrArg Subtype.val he
    change Function.update a u i = Function.update b u j at heq
    have hv := congrFun heq v
    simp only [Function.update_of_ne hne.symm] at hv
    apply Prod.ext
    · apply Subtype.ext
      funext x
      by_cases h : x = u
      · simpa [h, (mem_event.mp ha).2, (mem_event.mp hb).2] using hv
      · simpa [Function.update_of_ne h] using congrFun heq x
    · simpa using congrFun heq u
  have hc := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hc
  rw [le_div_iff₀ (by positivity), mass, mass, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

private lemma mass_true_le_one {X : Type*} [Fintype X] (P : X → Prop) : mass P ≤ 1 := by
  rw [mass, ← Finset.nnratCast_dens]
  exact_mod_cast (event P).dens_le_one

-- Expose one disagreeing pair at a time. Its first coordinate is fresh for all later tests.
private lemma mass_implication [Fintype V] {q w : ℕ} (hq : 0 < q) (U : Finset V)
    (L : List (Finset V)) (hL : L.Pairwise (fun A B => A ∩ B ⊆ U))
    (hw : ∀ A ∈ L, A.card ≤ w) :
    mass (fun c : V → Fin q => Set.InjOn c U ∧ ∀ A ∈ L, ¬ Set.InjOn c A) ≤
      ((w : ℝ) ^ 2 / q) ^ L.length := by
  classical
  induction L with
  | nil => simpa using mass_true_le_one (fun c : V → Fin q => Set.InjOn c U)
  | cons A L ih =>
    obtain ⟨hsep, hrest⟩ := List.pairwise_cons.mp hL
    let P (c : V → Fin q) := Set.InjOn c U ∧ ∀ B ∈ L, ¬ Set.InjOn c B
    let idx := (A ×ˢ A).filter (fun z => z.1 ∉ U ∧ z.1 ≠ z.2)
    have step := mass_cover (fun c : V → Fin q => Set.InjOn c U ∧ ∀ B ∈ A :: L, ¬ Set.InjOn c B)
      idx (fun z c => P c ∧ c z.1 = c z.2) (by
        intro c ⟨hu, hl⟩
        have hn := hl A (.head _)
        simp only [Set.InjOn, not_forall] at hn
        obtain ⟨a, ha, b, hb, he, hn⟩ := hn
        have hP : P c := ⟨hu, fun B hB => hl B (.tail _ hB)⟩
        by_cases h : a ∈ U
        · exact ⟨(b, a), mem_filter.mpr ⟨mk_mem_product hb ha,
            fun h' => hn (hu h h' he), Ne.symm hn⟩,
            hP, he.symm⟩
        · exact ⟨(a, b), mem_filter.mpr ⟨mk_mem_product ha hb, h, hn⟩, hP, he⟩)
    have one (z : V × V) (hz : z ∈ idx) : mass (fun c => P c ∧ c z.1 = c z.2) ≤ mass P / q := by
      obtain ⟨hab, hU, hne⟩ := mem_filter.mp hz
      apply mass_agree hq _ _ hne
      intro c i hc
      have same (S : Finset V) (hs : z.1 ∉ S) : Set.EqOn (Function.update c z.1 i) c S := by
        intro x hx
        have hne' : x ≠ z.1 := fun e => hs (e ▸ hx)
        exact Function.update_of_ne hne' ..
      refine ⟨(same U hU).injOn_iff.mpr hc.1, ?_⟩
      intro B hB hi
      exact hc.2 B hB ((same B (fun hb => hU (hsep B hB (mem_inter.mpr
        ⟨(mem_product.mp hab).1, hb⟩)))).injOn_iff.mp hi)
    have hidx : idx.card ≤ w ^ 2 := (card_filter_le ..).trans (by
      simpa [sq] using Nat.mul_le_mul (hw A (.head _)) (hw A (.head _)))
    have hind := ih hrest (fun B hB => hw B (.tail _ hB))
    calc
      _ ≤ _ := step.trans (sum_le_sum one)
      _ = (idx.card : ℝ) / q * mass P := by simp; ring
      _ ≤ (w : ℝ) ^ 2 / q * (((w : ℝ) ^ 2 / q) ^ L.length) := by
        have hn : 0 ≤ mass P := by unfold mass; positivity
        gcongr
        exact_mod_cast hidx
      _ = _ := by rw [List.length_cons, pow_succ _ L.length, mul_comm]

-- Transfer a two-event cover to real-valued mass using the finite-set density union bound.
private lemma mass_le_add {X : Type*} [Fintype X] {P : X → Prop} (Q R : X → Prop)
    (h : ∀ x, P x → Q x ∨ R x) : mass P ≤ mass Q + mass R := by
  classical
  have hs : event P ⊆ event Q ∪ event R := by simpa [Finset.subset_iff] using h
  simp only [mass, ← nnratCast_dens]
  exact_mod_cast (dens_le_dens hs).trans (dens_union_le _ _)

private def hit (F : Finset (Finset V)) (p : Finset V → Prop) := ∃ A ∈ F, p A
private def weight (F : Finset (Finset V)) := ∑ A ∈ F, (A.card + 1)
private def gain {q : ℕ} (F G : Finset (Finset V)) (c : V → Fin q) :=
  hit G (fun A => Set.InjOn c A) ∧ ¬ hit F (fun A => Set.InjOn c A)

-- Adjoin an implied subset and remove a term strictly containing it. The total weight drops.
private lemma compress_minimal [Fintype V] (q w r : ℕ) (hq : 0 < q) (F : Finset (Finset V))
    (hw : ∀ A ∈ F, A.card ≤ w) : ∃ G : Finset (Finset V),
    Irredundant G r ∧ (∀ A ∈ G, A.card ≤ w) ∧ (∀ A ∈ F, ∃ B ∈ G, B ⊆ A) ∧
    mass (gain (q := q) F G) ≤ weight F * ((w : ℝ) ^ 2 / q) ^ r := by
  classical
  by_cases hr : Irredundant F r
  · refine ⟨F, hr, hw, fun A ha => ⟨A, ha, Subset.rfl⟩, ?_⟩
    have he : event (gain (q := q) F F) = ∅ := by ext; simp [gain]
    rw [mass, he, card_empty, Nat.cast_zero, zero_div]
    positivity
  · simp only [Irredundant, not_forall, not_not] at hr
    obtain ⟨W, hW, U, hU, L, hl, hm, hp⟩ := hr
    let H := insert U (F.erase W)
    have hsmall : weight H < weight F := by
      have hle : weight H ≤ U.card + 1 + weight (F.erase W) := by
        by_cases h : U ∈ F.erase W
        · simp [H, insert_eq_of_mem h]
        · simp [H, weight, sum_insert h]
      have he : weight (F.erase W) + (W.card + 1) = weight F := sum_erase_add _ _ hW
      have := Finset.card_lt_card hU
      omega
    have hwidth : ∀ A ∈ H, A.card ≤ w := by
      intro A ha
      obtain rfl | h := mem_insert.mp ha
      · exact (card_le_card hU.le).trans (hw _ hW)
      · exact hw _ (mem_of_mem_erase h)
    obtain ⟨G, hr, hwG, hsub, hgain⟩ := compress_minimal q w r hq H hwidth
    refine ⟨G, hr, hwG, ?_, ?_⟩
    · intro A ha
      by_cases he : A = W
      · obtain ⟨B, hb, h⟩ := hsub U (mem_insert_self ..)
        exact ⟨B, hb, h.trans (he ▸ hU.le)⟩
      · exact hsub A (mem_insert_of_mem (mem_erase.mpr ⟨he, ha⟩))
    · let bad (c : V → Fin q) := Set.InjOn c U ∧ ∀ A ∈ L, ¬ Set.InjOn c A
      have cover (c : V → Fin q) (hc : gain F G c) : gain H G c ∨ bad c := by
        by_cases h : hit H (fun A => Set.InjOn c A)
        · obtain ⟨A, ha, hcol⟩ := h
          obtain rfl | hmem := mem_insert.mp ha
          · exact Or.inr ⟨hcol, fun A ha hco => hc.2 ⟨A, hm A ha, hco⟩⟩
          · exact (hc.2 ⟨A, mem_of_mem_erase hmem, hcol⟩).elim
        · exact Or.inl ⟨hc.1, h⟩
      have hb : mass bad ≤ ((w : ℝ) ^ 2 / q) ^ r := by
        simpa only [← hl] using mass_implication hq U L hp (fun A ha => hw A (hm A ha))
      calc
        _ ≤ _ := mass_le_add _ _ cover
        _ ≤ _ := add_le_add hgain hb
        _ = (weight H + 1 : ℝ) * ((w : ℝ) ^ 2 / q) ^ r := by ring
        _ ≤ _ := by gcongr; exact_mod_cast hsmall
termination_by weight F

private def row {n b : ℕ} (x : Fin n) : Fin n := ⟨x.val / b, (Nat.div_le_self ..).trans_lt x.isLt⟩

private def rowSelected {n b : ℕ} (f : Fin n → Fin b) (A : Finset (Fin n)) :=
  ∀ v ∈ A, (f (row (b := b) v)).val = v.val % b

private lemma mass_selected {n b : ℕ} (hb : 0 < b) (A : Finset (Fin n)) :
    mass (fun f : Fin n → Fin b => rowSelected f A) ≤ (1 / (b : ℝ)) ^ A.card := by
  classical
  let grid (v : Fin n) : Fin n × Fin b := (row (b := b) v, ⟨v.val % b, Nat.mod_lt _ hb⟩)
  have hinj : Function.Injective grid := by
    intro u v h
    have hr : u.val / b = v.val / b := congrArg (fun z => (z.1 : Fin n).val) h
    have hc : u.val % b = v.val % b := congrArg (fun z => (z.2 : Fin b).val) h
    apply Fin.ext
    simpa only [hr, hc, Nat.div_add_mod] using (Nat.div_add_mod u.val b).symm
  have he : event (fun f : Fin n → Fin b => rowSelected f A) =
      univ.filter (fun f => selected f (A.image grid)) := by
    ext f
    simp [rowSelected, selected, grid, Fin.ext_iff]
  have h := selected_rare hb (A.image grid) (w := A.card) (by rw [card_image_of_injective _ hinj])
  rw [mass, ← nnratCast_dens, he, one_div_pow]
  simpa using (NNRat.cast_le (K := ℝ)).mpr h

private structure Approx (n p w : ℕ) where
  terms : Finset (Finset (Fin n))
  small : Irredundant terms (p + 2)
  width : ∀ A ∈ terms, A.card ≤ w

-- A selected term of size k has probability at most b⁻ᵏ; count such terms by size.
private def wide {n p w b : ℕ} (F : Approx n p w) (h : ℕ) (f : Fin n → Fin b) :=
  ∃ A ∈ F.terms, h ≤ A.card ∧ rowSelected f A

private lemma wide_rare {n p w b : ℕ} (F : Approx n p w) (h : ℕ) (hb : 2 * (p + 1) ≤ b) :
    mass (wide (b := b) F h) ≤ (w + 1) * (1 / 2 : ℝ) ^ h := by
  classical
  let slice (k : ℕ) := F.terms.filter (·.card = k)
  let E (k : ℕ) (f : Fin n → Fin b) := ∃ A ∈ slice k, rowSelected f A
  have hs (k : ℕ) : (slice k).card ≤ (p + 1) ^ k := by
    apply card_irredundant
    · intro W hw U hU himp
      obtain ⟨L, hl, hm, hp⟩ := himp
      exact F.small W (mem_filter.mp hw).1 U hU ⟨L, hl, fun A ha => (mem_filter.mp (hm A ha)).1, hp⟩
    · intro A ha; exact (mem_filter.mp ha).2.le
  have hrate : ((p + 1 : ℕ) : ℝ) / b ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < b by omega)) (by norm_num), one_mul, mul_comm]
    exact_mod_cast hb
  have hk (k : ℕ) : mass (E k) ≤ (1 / 2 : ℝ) ^ k := calc
    _ ≤ _ := mass_cover _ (slice k) (fun A f => rowSelected f A) (fun _ hx => hx)
    _ ≤ ∑ _A ∈ slice k, (1 / (b : ℝ)) ^ k := sum_le_sum (fun A hA => by
      simpa only [(mem_filter.mp hA).2] using mass_selected (show 0 < b by omega) A)
    _ = ((slice k).card : ℝ) * (1 / b) ^ k := by simp
    _ ≤ (((p + 1 : ℕ) : ℝ) / b) ^ k := by
      simp only [div_pow, one_pow, mul_one_div]; gcongr; exact_mod_cast hs k
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hrate k
  have hcov (f : Fin n → Fin b) (hf : wide F h f) :
      ∃ i ∈ (range (w + 1)).filter (h ≤ ·), E i f := by
    obtain ⟨A, ha, hh, hsel⟩ := hf
    exact ⟨A.card, mem_filter.mpr ⟨mem_range_succ_iff.mpr (F.width A ha), hh⟩,
      A, mem_filter.mpr ⟨ha, rfl⟩, hsel⟩
  calc
    _ ≤ _ := mass_cover _ _ _ hcov
    _ ≤ ∑ _i ∈ (range (w + 1)).filter (h ≤ ·), (1 / 2 : ℝ) ^ h := sum_le_sum (fun i hi =>
      (hk i).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hi).2))
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      gcongr
      exact_mod_cast (card_filter_le ..).trans_eq (card_range _)

private abbrev Sample (n b q : ℕ) := (Fin n → Fin b) ⊕ (Fin n → Fin q)

private noncomputable def cost {n b q : ℕ} (P : Sample n b q → Prop) : ℝ :=
  mass (fun f => P (.inl f)) + mass (fun c => P (.inr c))

private def term {n b q : ℕ} : Sample n b q → Finset (Fin n) → Prop
  | .inl f, A => rowSelected f A
  | .inr c, A => Set.InjOn c A

private def side {n b q : ℕ} (z : Sample n b q) (a b : Prop) :=
  match z with | .inl _ => a → b | .inr _ => b → a

private noncomputable def bound (w h p q : ℕ) : ℝ :=
  2 * (w + 1) * (1 / 2 : ℝ) ^ h +
    ((w + 1) * (((p + 1) ^ w + 1) ^ 2) : ℕ) * ((w : ℝ) ^ 2 / q) ^ (p + 2)

-- Truncate unions at an AND gate. On a positive test, a discarded union has a wide operand.
private lemma combine_terms {n b q w h p : ℕ} (hb : 2 * (p + 1) ≤ b) (hq : 0 < q)
    (hh : 2 * h ≤ w) (d : Bool) (F G : Approx n p w) :
    ∃ (H : Approx n p w) (E : Sample n b q → Prop), cost E ≤ bound w h p q ∧
      ∀ z, ¬ E z → side z (combine d (hit F.terms (term z)) (hit G.terms (term z)))
        (hit H.terms (term z)) := by
  classical
  let M := ((F.terms ×ˢ G.terms).image (fun (A, B) => A ∪ B)).filter (·.card ≤ w)
  let T := if d then M else F.terms ∪ G.terms
  have hwidth : ∀ A ∈ T, A.card ≤ w := by
    intro A ha
    cases d <;> simp only [T, Bool.false_eq_true, ite_false, ite_true] at ha
    · exact (mem_union.mp ha).elim (F.width A) (G.width A)
    · exact (mem_filter.mp ha).2
  obtain ⟨H, hr, hw, sub, leak⟩ := compress_minimal q w (p + 2) hq T hwidth
  let E : Sample n b q → Prop := Sum.elim (fun f => wide F h f ∨ wide G h f) (gain T H)
  refine ⟨⟨H, hr, hw⟩, E, ?_, ?_⟩
  · have count (A : Approx n p w) := card_irredundant p w A.terms A.small A.width
    have hT : T.card ≤ ((p + 1) ^ w + 1) ^ 2 := by
      cases d
      · change (F.terms ∪ G.terms).card ≤ _
        apply (card_union_le ..).trans ((add_le_add (count F) (count G)).trans ?_)
        nlinarith [sq_nonneg (Int.ofNat ((p + 1) ^ w))]
      · change M.card ≤ _
        apply (card_filter_le ..).trans (card_image_le.trans ?_)
        rw [card_product]
        exact (Nat.mul_le_mul (count F) (count G)).trans (by rw [sq]; gcongr <;> omega)
    have hweight : weight T ≤ (w + 1) * ((p + 1) ^ w + 1) ^ 2 := calc
      _ ≤ ∑ _A ∈ T, (w + 1) := sum_le_sum (fun A ha => Nat.succ_le_succ (hwidth A ha))
      _ = (w + 1) * T.card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hT
    change mass (fun f => wide F h f ∨ wide G h f) + mass (gain (q := q) T H) ≤ _
    apply add_le_add
    · apply (mass_le_add _ _ (fun _ h => h)).trans
        ((add_le_add (wide_rare F h hb) (wide_rare G h hb)).trans ?_)
      ring_nf; rfl
    · exact leak.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hweight) (by positivity))
  · rintro (f | c) he
    · change ¬ (wide F h f ∨ wide G h f) at he
      change combine d (hit F.terms (rowSelected f)) (hit G.terms (rowSelected f)) →
        hit H (rowSelected f)
      suffices hit T (rowSelected f) → hit H (rowSelected f) by
        apply this ∘ ?_
        cases d
        · rintro (⟨A, ha, hs⟩ | ⟨A, ha, hs⟩)
          · exact ⟨A, mem_union_left _ ha, hs⟩
          · exact ⟨A, mem_union_right _ ha, hs⟩
        · rintro ⟨⟨A, ha, hs⟩, ⟨B, hb', ht⟩⟩
          have hA : A.card < h := lt_of_not_ge (fun hk => he (.inl ⟨A, ha, hk, hs⟩))
          have hB : B.card < h := lt_of_not_ge (fun hk => he (.inr ⟨B, hb', hk, ht⟩))
          exact ⟨A ∪ B, mem_filter.mpr ⟨mem_image.mpr ⟨(A, B), mk_mem_product ha hb', rfl⟩,
            (card_union_le ..).trans (by omega)⟩, fun v hv => (mem_union.mp hv).elim (hs v) (ht v)⟩
      rintro ⟨A, ha, hs⟩
      obtain ⟨B, hb', hba⟩ := sub A ha
      exact ⟨B, hb', fun v hv => hs v (hba hv)⟩
    · intro hh'
      have ht : hit T (fun A => Set.InjOn c A) := by
        by_contra hno
        exact he ⟨hh', hno⟩
      obtain ⟨A, ha, hc⟩ := ht
      cases d
      · exact (mem_union.mp ha).elim (fun h => Or.inl ⟨A, h, hc⟩) (fun h => Or.inr ⟨A, h, hc⟩)
      · obtain ⟨⟨B, D⟩, hBD, rfl⟩ := mem_image.mp (mem_filter.mp ha).1
        exact ⟨⟨B, (mem_product.mp hBD).1,
            hc.mono (by exact_mod_cast (subset_union_left (s₂ := D)))⟩,
          ⟨D, (mem_product.mp hBD).2, hc.mono (by exact_mod_cast (subset_union_right (s₁ := B)))⟩⟩

private lemma mass_false {X : Type*} [Fintype X] : mass (fun _ : X => False) = 0 := by
  simp [mass, event]

private lemma cost_or {n b q : ℕ} (E D : Sample n b q → Prop) :
    cost (fun z => E z ∨ D z) ≤ cost E + cost D := by
  unfold cost
  linarith [mass_le_add (fun f => E (.inl f)) (fun f => D (.inl f)) (fun _ h => h),
    mass_le_add (fun c => E (.inr c)) (fun c => D (.inr c)) (fun _ h => h)]

private lemma singleton_small {p : ℕ} (A : Finset V) : Irredundant {A} (p + 2) := by
  intro W hW U hU
  obtain rfl := mem_singleton.mp hW
  rintro ⟨L, hl, hm, hp⟩
  obtain _ | ⟨a, L⟩ := L
  · simp at hl
  obtain _ | ⟨b, L⟩ := L
  · simp at hl
  have ha : a = W := mem_singleton.mp (hm a (.head _))
  have hb : b = W := mem_singleton.mp (hm b (.tail _ (.head _)))
  have hab := (List.pairwise_cons.mp hp).1 b (.head _)
  exact hU.not_ge (by simpa [ha, hb] using hab)

private def nilApprox (n p w : ℕ) : Approx n p w where
  terms := ∅
  small := by simp [Irredundant]
  width := by simp

private def singleApprox {n p w : ℕ} (A : Finset (Fin n)) (ha : A.card ≤ w) : Approx n p w where
  terms := {A}
  small := singleton_small _
  width := by simpa using ha

private lemma fold_terms {n b q w h p : ℕ} (hb : 2 * (p + 1) ≤ b) (hq : 0 < q)
    (hh : 2 * h ≤ w) (d : Bool) (J : Finset ℕ) (A : ℕ → Approx n p w) :
    ∃ (H : Approx n p w) (E : Sample n b q → Prop), cost E ≤ J.card * bound w h p q ∧
      ∀ z, ¬ E z → side z (aggregate d J (fun j => hit (A j).terms (term z)))
        (hit H.terms (term z)) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    let H := if d then singleApprox (p := p) (∅ : Finset (Fin n))
        (by simp : (∅ : Finset (Fin n)).card ≤ w)
      else nilApprox n p w
    refine ⟨H, fun _ => False, by simp [cost, mass_false], ?_⟩
    rintro (f | c) _ <;> cases d <;>
      simp [H, nilApprox, singleApprox, side, aggregate, hit, term, rowSelected]
  | insert j J hj ih =>
    obtain ⟨G, E, hE, hg⟩ := ih
    obtain ⟨H, D, hD, hc⟩ := combine_terms hb hq hh d (A j) G
    refine ⟨H, fun z => E z ∨ D z, (cost_or E D).trans ((add_le_add hE hD).trans ?_), ?_⟩
    · rw [card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    · intro z hz
      obtain ⟨he, hd⟩ := not_or.mp hz
      have h1 := hg z he
      have h2 := hc z hd
      rw [aggregate_insert]
      cases z <;> cases d <;>
        simp only [side, combine, Bool.false_eq_true, ite_false, ite_true] at * <;> tauto

open Cslib.Complexity.Classes

private def ends {n : ℕ} (i : Fin (n * n)) : Finset (Fin n) :=
  let z := finProdFinEquiv.symm i
  {z.1, z.2}

open Classical in
private noncomputable def wire {n b q : ℕ} (z : Sample n b q) (i : Fin (n * n)) : Bool :=
  decide (term z (ends i))

-- Charge the new binary operations to distinct incoming wires, keeping earlier errors only once.
private lemma approximate_trace {n b q w h p : ℕ} (hb : 2 * (p + 1) ≤ b) (hq : 0 < q)
    (hh : 2 * h ≤ w) (hw : 2 ≤ w) (C : List (ACGate (n * n))) (wf : WellFormedCircuit C)
    (mono : IsMonotoneCircuit C) : ∃ (A : ℕ → Approx n p w) (E : Sample n b q → Prop),
    cost E ≤ (C.length : ℝ) ^ 2 * bound w h p q ∧ ∀ z, ¬ E z → ∀ j < C.length,
      side z ((circuitEval C (wire z)).getD j false) (hit (A j).terms (term z)) := by
  classical
  have hn : 0 ≤ bound w h p q := by unfold bound; positivity
  induction C using List.reverseRecOn with
  | nil => exact ⟨fun _ => nilApprox .., fun _ => False, by simp [cost, mass_false], by simp⟩
  | append_singleton C g ih =>
    have hwf : WellFormedCircuit C := by
      intro j hj
      have h := wf j (by simp; omega)
      rwa [List.getElem_append_left hj] at h
    obtain ⟨A, E, he, ha⟩ := ih hwf (fun g hg => mono g (List.mem_append_left _ hg))
    let J := (gateInputs g).toFinset
    have hj (j) (h : j ∈ J) : j < C.length := by
      apply wf C.length (by simp)
      simpa [J] using h
    have hc : J.card ≤ C.length := by
      simpa using card_le_card (show J ⊆ range C.length from fun j h => mem_range.mpr (hj j h))
    have fan (d : Bool) (hv : ∀ v (a : Fin (n * n) → Bool), gateValue v a g = true ↔
        aggregate d J (fun j => v.getD j false)) :
        ∃ (B : Approx n p w) (D : Sample n b q → Prop), cost D ≤ C.length * bound w h p q ∧
          ∀ z, ¬ E z → ¬ D z → side z (gateValue (circuitEval C (wire z)) (wire z) g)
            (hit B.terms (term z)) := by
      obtain ⟨B, D, hd, hf⟩ := fold_terms hb hq hh d J A
      refine ⟨B, D, hd.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hn), ?_⟩
      intro z hE hD
      rw [hv]
      have hs := hf z hD
      cases z with
      | inl f => exact hs ∘ aggregate_mono d J (fun j hi => ha _ hE _ (hj j hi))
      | inr c => exact aggregate_mono d J (fun j hi => ha _ hE _ (hj j hi)) ∘ hs
    have gate : ∃ (B : Approx n p w) (D : Sample n b q → Prop), cost D ≤ C.length * bound w h p q ∧
        ∀ z, ¬ E z → ¬ D z → side z (gateValue (circuitEval C (wire z)) (wire z) g)
          (hit B.terms (term z)) := by
      have hg := mono g (by simp)
      cases g with
      | var i =>
        have hwidth : (ends i).card ≤ w := (card_insert_le ..).trans (by simpa using hw)
        refine ⟨singleApprox (ends i) hwidth, fun _ => False, ?_, ?_⟩
        · simp only [cost, mass_false, add_zero]; positivity
        · rintro (f|c) _ _ <;> simp [gateValue, wire, hit, singleApprox, side]
      | andGate l => exact fan true (by simp [aggregate, J, gateValue, gateInputs])
      | orGate l => exact fan false (by simp [aggregate, J, gateValue, gateInputs])
      | const | modGate | notGate => exact hg.elim
    obtain ⟨B, D, hd, hg⟩ := gate
    refine ⟨Function.update A C.length B, fun z => E z ∨ D z, ?_, ?_⟩
    · apply (cost_or ..).trans ((add_le_add he hd).trans ?_)
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      rw [← add_mul]; gcongr; nlinarith
    · intro z hz j hj'
      obtain ⟨he, hd⟩ := not_or.mp hz
      rw [circuitEval_append_singleton]
      have hl : j ≤ C.length := by simpa using hj'
      rcases hl.lt_or_eq with h | rfl
      · rw [Function.update_of_ne h.ne, List.getD_append _ _ _ _ (by simpa)]
        exact ha z he j h
      · simpa [List.getD_append_right _ _ _ _
          (show (circuitEval C (wire z)).length ≤ C.length by simp)]
          using hg z he hd

private noncomputable def bits {n b q : ℕ} (z : Sample n b q) := List.ofFn (wire z)

private lemma bits_get {n b q : ℕ} (z : Sample n b q) (i : Fin (n * n)) :
    (bits z).getD i false = wire z i := by simp [bits, List.getD_eq_getElem?_getD]

private lemma bits_edge {n b q : ℕ} (z : Sample n b q) (u v : Fin n) :
    (bits z).getD (u.val * n + v.val) false = true ↔ term z {u, v} := by
  classical
  let i := finProdFinEquiv (u, v)
  have hi : i.val = u.val * n + v.val := by dsimp [i, finProdFinEquiv]; ring
  rw [← hi, bits_get]
  rw [wire, decide_eq_true_iff]
  have he : ends i = {u, v} := by
    unfold ends
    rw [show finProdFinEquiv.symm i = (u, v) from Equiv.symm_apply_apply _ _]
  rw [he]

-- The first s complete rows of width b each contribute one vertex to the planted clique.
private lemma positive_test {n b q s : ℕ} (hb : 0 < b) (hn : s * b ≤ n) (f : Fin n → Fin b) :
    cliqueOfSize n s (bits (Sum.inl f : Sample n b q)) := by
  classical
  have hs : s ≤ n := (Nat.le_mul_of_pos_right _ hb).trans hn
  let ix (i : Fin s) : Fin n := i.castLE hs
  let v (i : Fin s) := i.val * b + (f (ix i)).val
  have hv (i : Fin s) : v i < n := calc
    _ < (i.val + 1) * b := by dsimp [v]; rw [add_mul, one_mul]; omega
    _ ≤ _ := (Nat.mul_le_mul_right _ i.isLt).trans hn
  have hd (i : Fin s) : v i / b = i.val := by
    rw [show v i = b * i.val + (f (ix i)).val by simp [v, Nat.mul_comm],
      Nat.mul_add_div hb, Nat.div_eq_of_lt (f _).isLt, Nat.add_zero]
  have hm (i : Fin s) : v i % b = (f (ix i)).val := by simp [v, Nat.mod_eq_of_lt (f _).isLt]
  have inj : Function.Injective v := fun i j h =>
    Fin.ext ((hd i).symm.trans ((congrArg (· / b) h).trans (hd j)))
  refine ⟨univ.image v, by simp [card_image_of_injective _ inj], ?_, ?_⟩
  · rintro _ ha; obtain ⟨i, -, rfl⟩ := mem_image.mp ha; exact hv i
  · intro a ha b' hb' _
    obtain ⟨i, -, rfl⟩ := mem_image.mp ha
    obtain ⟨j, -, rfl⟩ := mem_image.mp hb'
    apply (bits_edge (.inl f : Sample n b q) ⟨_, hv i⟩ ⟨_, hv j⟩).2
    have good (i : Fin s) : (f (row (b := b) ⟨v i, hv i⟩)).val = v i % b := by
      rw [show row (b := b) ⟨v i, hv i⟩ = ix i from Fin.ext (hd i), hm]
    simpa [term, rowSelected] using And.intro (good i) (good j)

private lemma negative_test {n b q s : ℕ} (hs : q < s) (c : Fin n → Fin q) :
    ¬ cliqueOfSize n s (bits (.inr c : Sample n b q)) := by
  classical
  rintro ⟨W, hcard, hsub, hcl⟩
  let v (x : W) : Fin n := ⟨x, hsub x x.property⟩
  have inj : Function.Injective (c ∘ v) := by
    intro x y h
    by_contra hne
    have hv := (bits_edge (.inr c : Sample n b q) (v x) (v y)).1
      (hcl _ x.property _ y.property (fun he => hne (Subtype.ext he)))
    have he := hv (by simp : v x ∈ ({v x, v y} : Finset _))
      (by simp : v y ∈ ({v x, v y} : Finset _)) h
    exact hne (Subtype.ext (congrArg Fin.val he))
  have hc := Fintype.card_le_of_injective _ inj
  simp [hcard] at hc
  omega

private lemma test_bound {n b q s w h p : ℕ} (hb : 2 * (p + 1) ≤ b) (hq : 0 < q)
    (hh : 2 * h ≤ w) (hw : 2 ≤ w) (hn : s * b ≤ n) (hs : q < s) (hcoll : 2 * w ^ 2 ≤ q)
    (C : List (ACGate (n * n))) (wf : WellFormedCircuit C) (hm : IsMonotoneCircuit C)
    (correct : ∀ x : List Bool, x.length = n * n →
      ((circuitEval C (fun i => x.getD (i : ℕ) false)).getLast? = some true ↔ cliqueOfSize n s x)) :
    1 / 2 ≤ (C.length : ℝ) ^ 2 * bound w h p q := by
  classical
  let instPosB : NeZero b := ⟨by omega⟩
  let instPosQ : NeZero q := ⟨by omega⟩
  have out (z : Sample n b q) : (circuitEval C (wire z)).getLast? = some true ↔
      cliqueOfSize n s (bits z) := by
    simpa only [bits_get] using correct (bits z) (List.length_ofFn ..)
  have pos (f : Fin n → Fin b) := (out (.inl f)).2 (positive_test (by omega) hn f)
  have neg (c : Fin n → Fin q) := (out (.inr c)).not.mpr (negative_test hs c)
  have hlen : 0 < C.length := List.length_pos_iff.mpr (fun he => by
    have hp := pos (fun _ => 0); simp [he, circuitEval] at hp)
  obtain ⟨A, E, he, fit⟩ := approximate_trace hb hq hh hw C wf hm
  let j := C.length - 1
  have last (z : Sample n b q) : (circuitEval C (wire z)).getD j false = true ↔
      (circuitEval C (wire z)).getLast? = some true := by
    rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, length_circuitEval]
    change ((circuitEval C (wire z))[j]?).getD false = true ↔
      (circuitEval C (wire z))[j]? = some true
    cases (circuitEval C (wire z))[j]? <;> simp
  have hfits (z : Sample n b q) (hz : ¬ E z) := fit z hz j (show j < C.length by dsimp [j]; omega)
  have mp : 0 ≤ mass (fun f => E (.inl f)) := by unfold mass; positivity
  have mn : 0 ≤ mass (fun c => E (.inr c)) := by unfold mass; positivity
  apply le_trans _ he
  unfold cost
  by_cases hex : (A j).terms.Nonempty
  · obtain ⟨B, hB⟩ := hex
    have rare := mass_implication (V := Fin n) hq ∅ [B] (by simp) (w := w)
      (by simpa using (A j).width B hB)
    have hbad : mass (fun c : Fin n → Fin q => ¬ Set.InjOn c B) ≤ 1 / 2 := by
      apply le_trans (by simpa using rare)
      rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
      exact_mod_cast hcoll
    have cover (c : Fin n → Fin q) (_ : True) : ¬ Set.InjOn c B ∨ E (.inr c) := by
      by_contra! hno
      exact neg c ((last _).1 (hfits _ hno.2 ⟨B, hB, hno.1⟩))
    have ht := mass_le_add _ _ cover
    have ht' : mass (fun _ : Fin n → Fin q => True) = 1 := by simp [mass, event]
    linarith
  · have all (f : Fin n → Fin b) : E (.inl f) := by
      by_contra hf
      obtain ⟨B, hB, -⟩ := hfits _ hf ((last _).2 (pos f))
      exact hex ⟨B, hB⟩
    have ht : mass (fun f => E (.inl f)) = 1 := by simp [mass, event, all]
    linarith

private lemma overhead (k : ℕ) (hk : 8 ≤ k) : 2 * (2 * (8 * k + 1) + 1) ≤ 2 ^ (2 * k) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [Nat.mul_succ 2 k, pow_add]; norm_num; omega

-- For width 8k the loss per operation is small enough to force at least 2^k gates.
private lemma discrete_rate {n d k p q g : ℕ} (hn : 2 ≤ n) (hk : 8 ≤ k) (hd : 0 < d)
    (hnpow : n ≤ 2 ^ d) (hp : p = (4 * (8 * k) + 8) * d) (hpn : p + 1 ≤ n) (hwn : 8 * k + 1 ≤ n)
    (hq : 2 * (8 * k) ^ 2 ≤ q) (hg : 1 / 2 ≤ (g : ℝ) ^ 2 * bound (8 * k) (4 * k) p q) :
    (2 : ℝ) ^ k ≤ g := by
  let w := 8 * k
  let h := 4 * k
  let m := (w + 1) * (((p + 1) ^ w + 1) ^ 2)
  have hq' : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hrate : (w : ℝ) ^ 2 / q ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]; exact_mod_cast hq
  have hcap : (p + 1) ^ w + 1 ≤ n ^ (w + 1) := by
    have h1 : 1 ≤ n ^ w := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    calc
      _ ≤ n ^ w + n ^ w := Nat.add_le_add (Nat.pow_le_pow_left hpn _) h1
      _ = n ^ w * 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hn
  have hnum : m ≤ n ^ (2 * w + 3) := calc
    _ ≤ n * (n ^ (w + 1)) ^ 2 := Nat.mul_le_mul hwn (Nat.pow_le_pow_left hcap _)
    _ = _ := by rw [← pow_mul, ← pow_succ']; congr 1; omega
  have hshift : d * (2 * w + 3) + h ≤ p + 2 := by
    have hwd : w ≤ d * w := by simpa using Nat.mul_le_mul_right w hd
    have hle : h ≤ w := by dsimp [w, h]; omega
    change p = (4 * w + 8) * d at hp
    nlinarith
  have hmn : m * 2 ^ h ≤ 2 ^ (p + 2) := calc
    _ ≤ (2 ^ d) ^ (2 * w + 3) * 2 ^ h :=
      Nat.mul_le_mul_right _ (hnum.trans (Nat.pow_le_pow_left hnpow _))
    _ = _ := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hshift
  have negpart : (m : ℝ) * ((w : ℝ) ^ 2 / q) ^ (p + 2) ≤ 1 / (2 : ℝ) ^ h := calc
    _ ≤ (m : ℝ) * (1 / 2 : ℝ) ^ (p + 2) := by gcongr
    _ ≤ _ := by
      rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast hmn
  have B : bound w h p q ≤ (2 * ((w : ℝ) + 1) + 1) / 2 ^ h := by
    calc
      _ ≤ 2 * ((w : ℝ) + 1) * (1 / 2 : ℝ) ^ h + 1 / 2 ^ h := add_le_add le_rfl negpart
      _ = _ := by rw [one_div_pow]; ring
  have he := hg.trans (mul_le_mul_of_nonneg_left B (sq_nonneg _))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at he
  have hm' : (2 : ℝ) * (2 * ((w : ℝ) + 1) + 1) ≤ 2 ^ (2 * k) := by exact_mod_cast overhead k hk
  have hpow : (2 : ℝ) ^ h ≤ (g : ℝ) ^ 2 * 2 ^ (2 * k) := by
    nlinarith [mul_le_mul_of_nonneg_left hm' (sq_nonneg (g : ℝ))]
  rw [show h = 2 * k + 2 * k by dsimp [h]; omega, pow_add] at hpow
  have hsq := (le_of_mul_le_mul_right hpow (by positivity : 0 < (2 : ℝ) ^ (2 * k)))
  rw [Nat.mul_comm 2 k, pow_mul] at hsq
  nlinarith [sq_nonneg ((2 : ℝ) ^ k - g), pow_pos (by norm_num : (0 : ℝ) < 2) k]

open Filter

private lemma eventual_scale : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧
    2048 ≤ ((n : ℝ) / Real.logb 2 n) ^ ((1 : ℝ) / 3) := by
  have hl := (Real.isLittleO_logb_id_atTop (b := 2)).bound (c := 1 / (2048 : ℝ) ^ 3) (by norm_num)
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually hl] with n hn hlog
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 < Real.logb 2 n := Real.logb_pos (by norm_num) (by linarith)
  simp only [id_eq, Real.norm_of_nonneg hL.le, Real.norm_natCast] at hlog
  have hratio : (2048 : ℝ) ^ 3 ≤ n / Real.logb 2 n := (le_div_iff₀ hL).2 (by linarith)
  refine ⟨hn, ?_⟩
  calc
    (2048 : ℝ) = ((2048 : ℝ) ^ (3:ℕ)) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by norm_num) hratio (by norm_num)

private lemma clique_threshold {n : ℕ} {L x : ℝ} (hx : 0 ≤ x)
    (hcube : x ^ 3 = n / L) : ((n : ℝ) / (8 * L)) ^ ((2 : ℝ) / 3) = x ^ 2 / 4 := by
  have ht : (n : ℝ) / (8 * L) = (x / 2) ^ 3 := by rw [div_pow, hcube]; ring
  rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num; ring

-- Choose k from the cube-root scale and the number of witnesses from the binary logarithm.
private lemma rate_at {n : ℕ} (hn : 2 ≤ n)
    (hxlarge : 2048 ≤ ((n : ℝ) / Real.logb 2 n) ^ ((1 : ℝ) / 3))
    (C : List (ACGate (n * n))) (wf : WellFormedCircuit C) (hm : IsMonotoneCircuit C)
    (correct : ∀ x : List Bool, x.length = n * n →
      ((circuitEval C (fun i => x.getD (i : ℕ) false)).getLast? = some true ↔
        cliqueOfSize n ⌊((n : ℝ) / (8 * Real.logb 2 n)) ^ ((2 : ℝ) / 3)⌋₊ x)) :
    Real.exp ((Real.log 2 / 512) * ((n : ℝ) / Real.logb 2 n) ^ ((1 : ℝ) / 3)) ≤ C.length := by
  let L := Real.logb 2 n
  let x := ((n : ℝ) / L) ^ ((1 : ℝ) / 3)
  have hL : 1 ≤ L := (Real.logb_self_eq_one (by norm_num : (1 : ℝ)<2)) ▸
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  change 2048 ≤ x at hxlarge
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hcube : x ^ 3 = n / L := by
    dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hprod := (eq_div_iff hL0.ne').mp hcube
  let s := ⌊x ^ 2 / 4⌋₊
  let k := ⌊x / 256⌋₊
  let w := 8 * k
  let d := ⌈L⌉₊
  let p := (4 * w + 8) * d
  let b := 2 * (p + 1)
  have hs_le : (s : ℝ) ≤ x ^ 2 / 4 := Nat.floor_le (by positivity)
  have hk_le : (k : ℝ) ≤ x / 256 := Nat.floor_le (by positivity)
  have hk : 8 ≤ k := Nat.le_floor (by push_cast; linarith)
  have hk' : x / 256 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hw_le : (w : ℝ) ≤ x / 32 := by dsimp [w]; push_cast; linarith
  have hd_le : (d : ℝ) ≤ 2 * L := by have := Nat.ceil_lt_add_one hL0.le; dsimp [d]; linarith
  have hLd : L ≤ (d : ℝ) := Nat.le_ceil _
  have hd : 0 < d := by exact_mod_cast hL0.trans_le hLd
  have hp_le : ((p + 1:ℕ):ℝ) ≤ x * L := by
    have hcoef : 4 * (w : ℝ) + 8 ≤ x / 4 := by linarith
    have hmul := mul_le_mul hcoef hd_le (Nat.cast_nonneg _) (by positivity : 0 ≤ x / 4)
    dsimp [p]; push_cast; nlinarith [mul_le_mul_of_nonneg_right hxlarge hL0.le]
  have hsn : s * b ≤ n := by
    have hbr : (b : ℝ) ≤ 2 * (x * L) := by dsimp [b]; push_cast at hp_le ⊢; linarith
    have hmul := mul_le_mul hs_le hbr (Nat.cast_nonneg _) (by positivity : 0 ≤ x ^ 2 / 4)
    exact_mod_cast (show (s : ℝ) * (b : ℝ) ≤ n by
      nlinarith [mul_nonneg (pow_nonneg hx0.le 3) hL0.le])
  have hcoll : 2 * w ^ 2 + 1 ≤ s := by
    apply Nat.le_floor; push_cast
    have hsq := mul_self_le_mul_self (Nat.cast_nonneg w) hw_le
    nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 2048) hxlarge]
  have hwp : 2 ≤ w := by dsimp [w]; omega
  have hs1 : 1 ≤ s := by omega
  have hb_le : b ≤ n := (Nat.le_mul_of_pos_left _ hs1).trans hsn
  have hpn : p + 1 ≤ n := by dsimp [b] at hb_le; omega
  have hwn : w + 1 ≤ n := by dsimp [p] at hpn; nlinarith [Nat.mul_le_mul_left (4 * w + 8) hd]
  have hnpow : n ≤ 2 ^ d := by
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hLd
    rw [Real.rpow_natCast] at hr
    dsimp only [L] at hr
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at hr
    exact_mod_cast hr
  have hq : 0 < s - 1 := by
    have hpos : 0 < w ^ 2 := by positivity
    omega
  have hqbound : 2 * w ^ 2 ≤ s - 1 := by omega
  have hthreshold : ((n : ℝ) / (8 * Real.logb 2 n)) ^ ((2 : ℝ) / 3) = x ^ 2 / 4 :=
    clique_threshold hx0.le hcube
  have hlength := test_bound (b := b) (p := p) (q := s - 1) (w := w) (h := 4 * k)
    le_rfl hq (by dsimp [w]; omega) hwp hsn (by omega) hqbound C wf hm (by
      simpa only [hthreshold, s] using correct)
  have hg := discrete_rate hn hk hd hnpow (p := p) (q := s - 1) rfl hpn hwn hqbound hlength
  change Real.exp (Real.log 2 / 512 * x) ≤ _
  calc
    _ ≤ Real.exp ((k : ℝ) * Real.log 2) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right (show x / 512 ≤ (k : ℝ) by linarith)
        (Real.log_pos (by norm_num : (1 : ℝ)<2)).le
      linarith
    _ = (2 : ℝ) ^ k := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    _ ≤ _ := hg

/-- **Alon–Boppana: monotone circuits for clique need exponential size.** There are `c > 0` and
`n₀` such that for every `n ≥ n₀`, with `s = ⌊(n / (8 log₂ n)) ^ (2/3)⌋`, every well-formed
monotone circuit (input, and, or gates) on `n ^ 2` adjacency bits that computes `CLIQUE(n, s)`
has at least `exp (c (n / log₂ n) ^ (1/3))` gates (N. Alon and R. B. Boppana, *The monotone
circuit complexity of Boolean functions*, Combinatorica 7 (1987), 1-22, Section 1, refining
Razborov's approximation method; logarithms base `2`). Their bound counts gates of fan-in two.
Inputs here are `var` gates of the list, so each gate references at most `g` distinct earlier
gates, and a circuit with `g` gates of any fan-in has a fan-in-two equivalent with at most
`g ^ 2` gates, which only changes `c`. -/
public theorem alon_boppana_monotone_clique :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ C : List (ACGate (n * n)), WellFormedCircuit C → IsMonotoneCircuit C →
        (∀ x : List Bool, x.length = n * n →
          ((circuitEval C (fun i => x.getD (i : ℕ) false)).getLast? = some true ↔
            cliqueOfSize n ⌊((n : ℝ) / (8 * Real.logb 2 n)) ^ ((2 : ℝ) / 3)⌋₊ x)) →
          Real.exp (c * ((n : ℝ) / Real.logb 2 n) ^ ((1 : ℝ) / 3)) ≤ C.length := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp eventual_scale
  exact ⟨Real.log 2 / 512, by positivity, n₀, fun n hn =>
    rate_at (hn₀ n hn).1 (hn₀ n hn).2⟩

end MetaMathlibExt.Complexity.KeyTheorems.RazborovMonotoneClique
