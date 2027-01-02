/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MastermindSatisfiabilityDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin

/-!
# SAT reduces to Mastermind satisfiability

`satDec_polyManyOneRed_mastermindSatisfiability` reduces SAT to Mastermind via 3-colorability.
Two guesses exclude the padding color and fix the first three positions of the secret code.
A guess for each vertex then uses white pegs to require exactly one of its three colors.
For each edge and each color, a separate guess uses an auxiliary color to allow at most one
endpoint to have that color. A polynomial-time machine writes the encoded guesses row by row.

Source:
J. Stuckman and G.-Q. Zhang, "Mastermind is NP-complete", INFOCOMP Journal of Computer
Science 5(2) (2006), 25-28, arXiv:cs/0512049 (Definition 2.1, Section 2.1, Theorem 2.1).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiability

open BitstringEncoding ComplexityTheory Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits)
open Cslib.Complexity.Karp
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)

private abbrev Edge := ℕ × ℕ
private abbrev Guess := List ℕ × ℕ × ℕ

private def vertexColor (u a : ℕ) : ℕ := 4 + 4 * u + a
private def edgeColor (n : ℕ) (e : Edge) (a : ℕ) : ℕ := 3 + 4 * (3 * (e.1 * n + e.2) + a)
private def palette (n : ℕ) : ℕ := 4 + 4 * (n + 3 * n * n + 3)

private theorem vertexColor_lt {n u a : ℕ} (hu : u < n) (ha : a < 3) :
    vertexColor u a < palette n := by
  unfold vertexColor palette
  omega

private theorem edgeColor_lt {n : ℕ} {e : Edge} {a : ℕ}
    (hu : e.1 < n) (hv : e.2 < n) (ha : a < 3) : edgeColor n e a < palette n := by
  have h := Nat.mul_le_mul_right n (show e.1 + 1 ≤ n by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  unfold edgeColor palette
  nlinarith

private theorem vertexColor_eq {u v a b : ℕ} (ha : a < 3) (hb : b < 3) :
    vertexColor u a = vertexColor v b ↔ u = v ∧ a = b := by
  unfold vertexColor
  omega

private theorem vertexColor_ne_edgeColor {n u a b : ℕ} {e : Edge} (ha : a < 3) :
    vertexColor u a ≠ edgeColor n e b := by
  unfold vertexColor edgeColor
  omega

private theorem edgeColor_eq {n a b : ℕ} {e f : Edge} (he : e.2 < n) (hf : f.2 < n)
    (ha : a < 3) (hb : b < 3) : edgeColor n e a = edgeColor n f b ↔ e = f ∧ a = b := by
  constructor
  · intro h
    simp only [edgeColor] at h
    have hm : e.1 * n + e.2 = f.1 * n + f.2 := by omega
    have hfirst : e.1 = f.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hl | hl
      · have := Nat.mul_le_mul_right n (show e.1 + 1 ≤ f.1 by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      · have := Nat.mul_le_mul_right n (show f.1 + 1 ≤ e.1 by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
    rw [hfirst] at hm
    exact ⟨Prod.ext hfirst (by omega), by omega⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private def vertexHead (u : ℕ) : List ℕ :=
  [vertexColor u 0, vertexColor u 1, vertexColor u 2]

private def edgeHead (n : ℕ) (e : Edge) (a : Fin 3) : List ℕ :=
  [vertexColor e.1 a, vertexColor e.2 a, edgeColor n e a]

private def zeroGuess (t : ℕ) : Guess := (List.replicate (3 + t) 0, 0, 0)
private def pinGuess (t : ℕ) : Guess := ([1, 1, 1] ++ List.replicate t 0, 3, 0)
private def probe (t : ℕ) (head : List ℕ) : Guess := (head ++ List.replicate t 0, 0, 1)

private def padding (n : ℕ) (es : List Edge) : ℕ := n + 3 * (bitEncode es).length

private def instanceOf (n : ℕ) (es : List Edge) : MastermindSatisfiabilityInstance :=
  let t := padding n es
  (palette n, 3 + t, zeroGuess t :: pinGuess t ::
    ((List.range n).reverse.map (fun u => probe t (vertexHead u)) ++
      (es.product (List.finRange 3)).map (fun (e, a) => probe t (edgeHead n e a))))

private def codeColors {k l : ℕ} (s : Fin l → Fin k) : List ℕ :=
  List.ofFn fun i => (s i).val

private theorem mem_codeColors {k l c : ℕ} {s : Fin l → Fin k} :
    c ∈ codeColors s ↔ ∃ i, (s i).val = c := by
  simp [codeColors, List.mem_ofFn]

private theorem matches_count {k l : ℕ} (s : Fin l → Fin k) {g : List ℕ}
    (hg : g.length = l) :
    colorMatches g s = ∑ j : Fin k, min (g.count j.val) ((codeColors s).count j.val) := by
  have h : List.ofFn (fun i : Fin l => g.getD i 0) = g := by
    apply List.ext_getElem (by simp [hg])
    intro i hi hj
    rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hj]
  unfold colorMatches codeColors
  apply Finset.sum_congr rfl
  intro j _
  rw [List.count_ofFn, ← h, List.count_ofFn, h]
  congr 2

private theorem zero_score {k t : ℕ} (s : Fin (3 + t) → Fin k) :
    score (zeroGuess t).1 s = (0, 0) ↔ 0 ∉ codeColors s := by
  have hg (i : Fin (3 + t)) : (zeroGuess t).1.getD i 0 = 0 := by
    change (List.replicate (3 + t) 0).getD i 0 = 0
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_replicate] using i.isLt)]
    exact List.getElem_replicate _
  have hb : blackPegs (zeroGuess t).1 s = 0 ↔ 0 ∉ codeColors s := by
    simp only [blackPegs, hg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
      Finset.mem_filter, Finset.mem_univ, true_and, mem_codeColors, not_exists]
    exact forall_congr' fun i => ne_comm
  refine ⟨fun h => hb.mp (congrArg Prod.fst h), fun h => ?_⟩
  have hm : colorMatches (zeroGuess t).1 s = 0 := by
    rw [matches_count _ (by simp [zeroGuess])]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j.val = 0
    · simp [hj, List.count_eq_zero_of_not_mem h]
    · simp [zeroGuess, List.count_replicate, Ne.symm hj]
  simp [score, hb.mpr h, hm]

private theorem black_head {k t a b c : ℕ} (s : Fin (3 + t) → Fin k)
    (hz : 0 ∉ codeColors s) :
    blackPegs ([a, b, c] ++ List.replicate t 0) s =
      (if a = (s ⟨0, by omega⟩).val then 1 else 0) +
      (if b = (s ⟨1, by omega⟩).val then 1 else 0) +
      (if c = (s ⟨2, by omega⟩).val then 1 else 0) := by
  unfold blackPegs
  rw [Finset.card_filter, Fin.sum_univ_add]
  have ht (i : Fin t) : ([a, b, c] ++ List.replicate t 0).getD (Fin.natAdd 3 i) 0 = 0 := by
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp [List.getD_eq_getElem?_getD]
  have hn (i : Fin (3 + t)) : 0 ≠ (s i).val :=
    fun h => hz (mem_codeColors.mpr ⟨i, h.symm⟩)
  simp only [ht, ite_eq_right (hn _), Finset.sum_const_zero, Nat.add_zero, Fin.sum_univ_three]
  rfl

private theorem pins_of_score {k t : ℕ} {s : Fin (3 + t) → Fin k}
    (hz : 0 ∉ codeColors s) (h : score (pinGuess t).1 s = (3, 0)) :
    ∀ i : Fin (3 + t), i.val < 3 → (s i).val = 1 := by
  have hb : blackPegs (pinGuess t).1 s = 3 := congrArg Prod.fst h
  rw [pinGuess, black_head _ hz] at hb
  intro i hi
  have hindex : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩ := by
    simp only [Fin.ext_iff]
    omega
  rcases hindex with h | h | h <;> rw [h] <;> split_ifs at hb <;> omega

private theorem pin_score {k t : ℕ} {s : Fin (3 + t) → Fin k} (hk : 1 < k)
    (hz : 0 ∉ codeColors s) (hp : ∀ i : Fin (3 + t), i.val < 3 → (s i).val = 1) :
    score (pinGuess t).1 s = (3, 0) := by
  have hb : blackPegs (pinGuess t).1 s = 3 := by
    rw [pinGuess, black_head _ hz]
    rw [hp _ (by change 0 < 3; decide), hp _ (by change 1 < 3; decide),
      hp _ (by change 2 < 3; decide)]
    decide
  have hm : colorMatches (pinGuess t).1 s ≤ 3 := by
    rw [matches_count _ (by simp [pinGuess]; omega), Finset.sum_eq_single (⟨1, hk⟩ : Fin k)]
    · apply (min_le_left _ _).trans
      simp [pinGuess, List.count_replicate]
    · intro j _ hj
      have hn : j.val ≠ 1 := fun h => hj (Fin.ext h)
      by_cases hzero : j.val = 0
      · simp [hzero, List.count_eq_zero_of_not_mem hz]
      · simp [pinGuess, List.count_replicate, Ne.symm hn, Ne.symm hzero]
    · simp
  simp [score, hb, Nat.sub_eq_zero_of_le hm]

open scoped Classical in
private def present (xs : List ℕ) (c : ℕ) : ℕ := if c ∈ xs then 1 else 0

private theorem min_count (xs : List ℕ) (c : ℕ) : min 1 (xs.count c) = present xs c := by
  by_cases h : c ∈ xs
  · simp [present, h]
  · simp [present, h, List.count_eq_zero_of_not_mem h]

open scoped Classical in
private theorem probe_score {k t a b c : ℕ} (s : Fin (3 + t) → Fin k)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hak : a < k) (hbk : b < k) (hck : c < k)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hz : 0 ∉ codeColors s)
    (hp : ∀ i : Fin (3 + t), i.val < 3 → (s i).val = 1) :
    score (probe t [a, b, c]).1 s =
      (0, present (codeColors s) a + present (codeColors s) b + present (codeColors s) c) := by
  have hblack : blackPegs (probe t [a, b, c]).1 s = 0 := by
    rw [probe, black_head _ hz]
    rw [hp _ (by change 0 < 3; decide), hp _ (by change 1 < 3; decide),
      hp _ (by change 2 < 3; decide)]
    simp [show a ≠ 1 by omega, show b ≠ 1 by omega, show c ≠ 1 by omega]
  simp only [score, hblack, Nat.sub_zero, Prod.mk.injEq, true_and]
  rw [matches_count _ (by simp [probe]; omega)]
  let x : Fin k := ⟨a, hak⟩
  let y : Fin k := ⟨b, hbk⟩
  let z : Fin k := ⟨c, hck⟩
  have hterm (j : Fin k) :
      min ((probe t [a, b, c]).1.count j.val) ((codeColors s).count j.val) =
        (if j = x then present (codeColors s) a else 0) +
        (if j = y then present (codeColors s) b else 0) +
        (if j = z then present (codeColors s) c else 0) := by
    rcases eq_or_ne j x with rfl | hx
    · simp [x, y, z, probe, List.count_replicate, Fin.ext_iff, hab, hac, Ne.symm hab, Ne.symm hac,
        show 0 ≠ a by omega, min_count]
    rcases eq_or_ne j y with rfl | hy
    · simp [x, y, z, probe, List.count_replicate, Fin.ext_iff, hab, hbc, Ne.symm hab, Ne.symm hbc,
        show 0 ≠ b by omega, min_count]
    rcases eq_or_ne j z with rfl | hz'
    · simp [x, y, z, probe, List.count_replicate, Fin.ext_iff, hac, hbc, Ne.symm hac, Ne.symm hbc,
        show 0 ≠ c by omega, min_count]
    have hja : j.val ≠ a := fun h => hx (Fin.ext h)
    have hjb : j.val ≠ b := fun h => hy (Fin.ext h)
    have hjc : j.val ≠ c := fun h => hz' (Fin.ext h)
    by_cases hj : j.val = 0
    · simp [hx, hy, hz', hj, List.count_eq_zero_of_not_mem hz]
    · simp [hx, hy, hz', probe, List.count_replicate, Ne.symm hja,
        Ne.symm hjb, Ne.symm hjc, Ne.symm hj]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private def EdgeBounds (n : ℕ) (es : List Edge) : Prop :=
  ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2

private theorem wellFormed_instanceOf {n : ℕ} {es : List Edge} (hd : es.Nodup)
    (he : EdgeBounds n es) : WellFormed (instanceOf n es) := by
  have hk : 1 < palette n := by unfold palette; omega
  let t := padding n es
  let vg := (List.range n).reverse.map (fun u => probe t (vertexHead u))
  let eg := (es.product (List.finRange 3)).map (fun (e, a) => probe t (edgeHead n e a))
  change 1 < palette n ∧ ((zeroGuess t :: pinGuess t :: (vg ++ eg)).map Prod.fst).Nodup ∧ _
  refine ⟨hk, ?_, ?_⟩
  · simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.map_append,
      List.mem_append, not_or]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro h
      have := congrArg List.head? h
      simp [zeroGuess, pinGuess, List.replicate_add] at this
    · simp [vg, List.mem_map, zeroGuess, vertexHead, probe, List.replicate_add, vertexColor]
    · simp [eg, List.mem_map, zeroGuess, edgeHead, probe, List.replicate_add, vertexColor]
    · simp [vg, List.mem_map, pinGuess, vertexHead, probe, vertexColor]
    · simp [eg, List.mem_map, pinGuess, edgeHead, probe, vertexColor]
      omega
    · rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · simp only [vg, List.map_map]
        apply (List.nodup_map_iff_inj_on (List.nodup_reverse.mpr List.nodup_range)).mpr
        intro u _ v _ h
        have h0 := congrArg List.head? h
        simpa [vertexHead, probe, vertexColor] using h0
      · simp only [eg, List.map_map]
        apply (List.nodup_map_iff_inj_on (hd.product (List.nodup_finRange 3))).mpr
        rintro ⟨e, a⟩ hem ⟨f, b⟩ hfm h
        have hh := congrArg (fun l : List ℕ => l[2]?) h
        have hc : edgeColor n e a = edgeColor n f b := by
          simpa [probe, edgeHead, Function.comp_apply] using hh
        obtain ⟨hef, hab⟩ := (edgeColor_eq (he e (List.mem_product.mp hem).1).2.1
          (he f (List.mem_product.mp hfm).1).2.1 a.isLt b.isLt).mp hc
        exact Prod.ext hef (Fin.ext hab)
      · intro g hg q hq heq
        simp only [vg, List.map_map] at hg
        simp only [eg, List.map_map] at hq
        obtain ⟨u, -, rfl⟩ := List.mem_map.mp hg
        obtain ⟨⟨e, a⟩, -, rfl⟩ := List.mem_map.mp hq
        have h2 := congrArg (fun l : List ℕ => l[2]?) heq
        exact vertexColor_ne_edgeColor (by decide : 2 < 3)
          (by simpa [vg, eg, probe, vertexHead, edgeHead] using h2)
  · intro q hq
    change q.1.length = 3 + t ∧ ∀ c ∈ q.1, c < palette n
    change q ∈ zeroGuess t :: pinGuess t :: (vg ++ eg) at hq
    simp only [List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | rfl | h | h
    · simp [zeroGuess, Nat.zero_lt_of_lt hk]
    · simp [pinGuess, hk, Nat.zero_lt_of_lt hk]
      omega
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      have hu' := List.mem_range.mp (List.mem_reverse.mp hu)
      simp [probe, vertexHead, Nat.zero_lt_of_lt hk, vertexColor_lt hu']
      omega
    · obtain ⟨⟨e, a⟩, ham, rfl⟩ := List.mem_map.mp h
      obtain ⟨hu, hv, _⟩ := he e (List.mem_product.mp ham).1
      simp [probe, edgeHead, Nat.zero_lt_of_lt hk, vertexColor_lt hu a.isLt,
        vertexColor_lt hv a.isLt, edgeColor_lt hu hv a.isLt]
      omega

private theorem vertex_probe {n t u : ℕ} (hu : u < n) {s : Fin (3 + t) → Fin (palette n)}
    (hz : 0 ∉ codeColors s) (hp : ∀ i : Fin (3 + t), i.val < 3 → (s i).val = 1) :
    score (probe t (vertexHead u)).1 s =
      (0, present (codeColors s) (vertexColor u 0) +
        present (codeColors s) (vertexColor u 1) + present (codeColors s) (vertexColor u 2)) := by
  apply probe_score s (by unfold vertexColor; omega) (by unfold vertexColor; omega)
    (by unfold vertexColor; omega) (vertexColor_lt hu (by decide))
    (vertexColor_lt hu (by decide)) (vertexColor_lt hu (by decide)) _ _ _ hz hp
  all_goals unfold vertexColor; omega

private theorem edge_probe {n t : ℕ} {e : Edge} (hu : e.1 < n) (hv : e.2 < n)
    (hne : e.1 ≠ e.2) (a : Fin 3) {s : Fin (3 + t) → Fin (palette n)}
    (hz : 0 ∉ codeColors s) (hp : ∀ i : Fin (3 + t), i.val < 3 → (s i).val = 1) :
    score (probe t (edgeHead n e a)).1 s =
      (0, present (codeColors s) (vertexColor e.1 a) +
        present (codeColors s) (vertexColor e.2 a) + present (codeColors s) (edgeColor n e a)) := by
  exact probe_score s (by unfold vertexColor; omega) (by unfold vertexColor; omega)
    (by unfold edgeColor; omega) (vertexColor_lt hu a.isLt) (vertexColor_lt hv a.isLt)
    (edgeColor_lt hu hv a.isLt) (fun h => hne ((vertexColor_eq a.isLt a.isLt).mp h).1)
    (vertexColor_ne_edgeColor a.isLt) (vertexColor_ne_edgeColor a.isLt) hz hp

private theorem proper_of_feasible {n : ℕ} {es : List Edge} (he : EdgeBounds n es)
    (h : MastermindSatisfiabilityFeasible (instanceOf n es)) : ∃ f, ColProper f es := by
  classical
  let t := padding n es
  change ∃ s : Fin (3 + t) → Fin (palette n), ∀ q ∈ (instanceOf n es).2.2, score q.1 s = q.2 at h
  obtain ⟨s, hs⟩ := h
  have hz := (zero_score s).mp (hs (zeroGuess t) (by simp [instanceOf, t]))
  have hp := pins_of_score hz (hs (pinGuess t) (by simp [instanceOf, t]))
  have hvertex (u : ℕ) (hu : u < n) : ∃ a : Fin 3, vertexColor u a.val ∈ codeColors s := by
    have hv := congrArg Prod.snd (hs (probe t (vertexHead u)) (by
      simp only [instanceOf, List.mem_cons, List.mem_append]
      have hm := List.mem_reverse.mpr (List.mem_range.mpr hu)
      exact Or.inr (Or.inr (Or.inl (List.mem_map.mpr ⟨u, hm, rfl⟩)))))
    rw [vertex_probe hu hz hp] at hv
    by_contra hnone
    have h0 : vertexColor u 0 ∉ codeColors s := fun h => hnone ⟨0, h⟩
    have h1 : vertexColor u 1 ∉ codeColors s := fun h => hnone ⟨1, h⟩
    have h2 : vertexColor u 2 ∉ codeColors s := fun h => hnone ⟨2, h⟩
    simp [probe, present, h0, h1, h2] at hv
  let f (u : ℕ) : Fin 3 := if hu : u < n then (hvertex u hu).choose else 0
  refine ⟨f, fun e hem h => ?_⟩
  obtain ⟨hu, hv, hne⟩ := he e hem
  have hm (u : ℕ) (hu : u < n) : vertexColor u (f u).val ∈ codeColors s := by
    simpa [f, hu] using (hvertex u hu).choose_spec
  have hedge := congrArg Prod.snd (hs (probe t (edgeHead n e (f e.1))) (by
    simp only [instanceOf, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr (Or.inr (List.mem_map.mpr
      ⟨(e, f e.1), List.mem_product.mpr ⟨hem, List.mem_finRange _⟩, rfl⟩)))))
  rw [edge_probe hu hv hne (f e.1) hz hp] at hedge
  have him := hm e.2 hv
  rw [← h] at him
  simp [probe, present, hm e.1 hu, him] at hedge
  omega

private theorem edge_count_le_bits (es : List Edge) : es.length ≤ (bitEncode es).length := by
  change es.length ≤ ((es.map bitEncode).map delimit).flatten.length
  simpa only [List.length_map] using length_le_length_flatten_delimit (es.map bitEncode)

private def chosenSlack (n : ℕ) (f : ℕ → Fin 3) (e : Edge) (a : Fin 3) : ℕ :=
  if f e.1 = a ∨ f e.2 = a then 2 else edgeColor n e a

private def witnessColors (n : ℕ) (es : List Edge) (f : ℕ → Fin 3) : List ℕ :=
  [1, 1, 1] ++ ((List.range n).map (fun u => vertexColor u (f u)) ++
    ((es.product (List.finRange 3)).map (fun (e, a) => chosenSlack n f e a) ++
      List.replicate (3 * (bitEncode es).length - 3 * es.length) 2))

private theorem witness_length (n : ℕ) (es : List Edge) (f : ℕ → Fin 3) :
    (witnessColors n es f).length = 3 + padding n es := by
  have := edge_count_le_bits es
  have hprod : (es.product (List.finRange 3)).length = es.length * 3 := by
    simp [List.product, List.length_flatMap]
  simp only [witnessColors, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_range, hprod,
    List.length_replicate, padding]
  omega

private theorem witness_vertex {n : ℕ} {es : List Edge} {f : ℕ → Fin 3}
    {u : ℕ} (hu : u < n) (a : Fin 3) :
    vertexColor u a ∈ witnessColors n es f ↔ f u = a := by
  have hne (v : ℕ) (b : Fin 3) : vertexColor v b ≠ 1 ∧ vertexColor v b ≠ 2 := by
    unfold vertexColor
    omega
  simp only [witnessColors, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range, List.mem_replicate, (hne u a).1, (hne u a).2, false_or,
    and_false, or_false]
  have hs (e : Edge) (b : Fin 3) : chosenSlack n f e b ≠ vertexColor u a := by
    unfold chosenSlack
    split
    · exact (hne u a).2.symm
    · exact (vertexColor_ne_edgeColor a.isLt).symm
  constructor
  · rintro (⟨v, hv, h⟩ | ⟨⟨e, b⟩, _, h⟩)
    · obtain ⟨rfl, hab⟩ := (vertexColor_eq (f v).isLt a.isLt).mp h
      exact Fin.ext hab
    · exact (hs e b h).elim
  · intro h
    exact Or.inl ⟨u, hu, by rw [h]⟩

private theorem witness_edge {n : ℕ} {es : List Edge} {f : ℕ → Fin 3}
    (he : EdgeBounds n es) {e : Edge} (hem : e ∈ es) (a : Fin 3) :
    edgeColor n e a ∈ witnessColors n es f ↔ ¬(f e.1 = a ∨ f e.2 = a) := by
  have hne : edgeColor n e a ≠ 1 ∧ edgeColor n e a ≠ 2 := by unfold edgeColor; omega
  simp only [witnessColors, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range, List.mem_replicate, hne.1, hne.2, false_or, and_false, or_false]
  constructor
  · rintro (⟨v, _, h⟩ | ⟨⟨e', b⟩, hm, h⟩)
    · exact (vertexColor_ne_edgeColor (f v).isLt h).elim
    · change chosenSlack n f e' b = edgeColor n e a at h
      unfold chosenSlack at h
      split at h
      · exact (hne.2 h.symm).elim
      · rename_i hno
        obtain ⟨rfl, hab⟩ := (edgeColor_eq (he e' (List.mem_product.mp hm).1).2.1
          (he e hem).2.1 b.isLt a.isLt).mp h
        simpa [show b = a from Fin.ext hab] using hno
  · intro h
    exact Or.inr ⟨(e, a), List.mem_product.mpr ⟨hem, List.mem_finRange _⟩,
      by simp [chosenSlack, h]⟩

private theorem feasible_of_proper {n : ℕ} {es : List Edge} (he : EdgeBounds n es)
    {f : ℕ → Fin 3} (hf : ColProper f es) :
    MastermindSatisfiabilityFeasible (instanceOf n es) := by
  let xs := witnessColors n es f
  let t := padding n es
  have hl : xs.length = 3 + t := witness_length n es f
  have hk : 1 < palette n := by unfold palette; omega
  have hbound : ∀ c ∈ xs, 0 < c ∧ c < palette n := by
    intro c hm
    simp only [xs, witnessColors, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map, List.mem_replicate] at hm
    rcases hm with (rfl | rfl | rfl) | ⟨u, hu, rfl⟩ | ⟨⟨e, a⟩, hem, rfl⟩ | ⟨_, rfl⟩
    · omega
    · omega
    · omega
    · exact ⟨by unfold vertexColor; omega, vertexColor_lt (List.mem_range.mp hu) (f u).isLt⟩
    · obtain ⟨hu, hv, _⟩ := he e (List.mem_product.mp hem).1
      simp only at *
      unfold chosenSlack
      split
      · unfold palette; omega
      · exact ⟨by unfold edgeColor; omega, edgeColor_lt hu hv a.isLt⟩
    · unfold palette; omega
  let s (i : Fin (3 + t)) : Fin (palette n) :=
    ⟨xs[i.val]'(by omega), (hbound _ (List.getElem_mem (by omega))).2⟩
  have hs : codeColors s = xs := by
    apply List.ext_getElem (by simp [codeColors, hl])
    intro i hi hj
    simp [codeColors, s]
  have hz : 0 ∉ codeColors s := fun h => by
    rw [hs] at h
    exact (Nat.lt_irrefl 0) (hbound _ h).1
  have hp (i : Fin (3 + t)) (hi : i.val < 3) : (s i).val = 1 := by
    have hindex : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    change xs[i.val]'(by omega) = 1
    rcases hindex with h | h | h <;> simp [h, xs, witnessColors]
  change ∃ s : Fin (3 + t) → Fin (palette n), ∀ q ∈ (instanceOf n es).2.2, score q.1 s = q.2
  refine ⟨s, fun q hq => ?_⟩
  simp only [instanceOf, List.mem_cons, List.mem_append] at hq
  rcases hq with rfl | rfl | h | h
  · exact (zero_score s).mpr hz
  · exact pin_score hk hz hp
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    have hu' := List.mem_range.mp (List.mem_reverse.mp hu)
    change score (probe t (vertexHead u)).1 s = (0, 1)
    rw [vertex_probe hu' hz hp, hs]
    have hv (a : Fin 3) :
        present xs (vertexColor u a) = (if f u = a then 1 else 0) := by
      simp only [xs, present, witness_vertex hu' a]
    change (0, present xs (vertexColor u (0 : Fin 3)) + present xs (vertexColor u (1 : Fin 3)) +
      present xs (vertexColor u (2 : Fin 3))) = (0, 1)
    rw [hv 0, hv 1, hv 2]
    generalize f u = a
    fin_cases a <;> decide
  · obtain ⟨⟨e, a⟩, hem, rfl⟩ := List.mem_map.mp h
    have hem' := (List.mem_product.mp hem).1
    obtain ⟨hu, hv, hne⟩ := he e hem'
    change score (probe t (edgeHead n e a)).1 s = (0, 1)
    rw [edge_probe hu hv hne a hz hp, hs]
    have hn := hf e hem'
    by_cases h₁ : f e.1 = a <;> by_cases h₂ : f e.2 = a <;>
      simp_all [xs, probe, present, witness_vertex hu a, witness_vertex hv a,
        witness_edge he hem' a]

/-! ### Writing the instance in polynomial time -/

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe polySize)
open GraphColoring.Transducer (convF isPolyTime_convF)
open GraphColoring.Hardness (convF_encodeE target)

private def frames (ps : List Bits) := ps.flatMap delimit

private noncomputable def writeState (p : Polynomial ℕ) (ctx todo done : Bits) : Bits :=
  delimit ctx ++ (delimit todo ++
    (delimit (List.replicate ((Polynomial.X * p).eval (delimit ctx ++ todo).length) false) ++ done))

private noncomputable def writeStep (p : Polynomial ℕ) (row : Bits → Bits) (s : Bits) : Bits :=
  let ctx := firstFrame s
  let todo := firstFrame (afterFrame s)
  let next := writeState p ctx (afterFrame todo) (afterFrame^[3] s ++ row (delimit ctx ++ todo))
  if todo.isEmpty then s else if decide (next.length ≤ s.length) then next else s

private theorem polyWriteState (p : Polynomial ℕ) {c r d : Bits → Bits}
    (hc : IsPolyTime c) (hr : IsPolyTime r) (hd : IsPolyTime d) :
    IsPolyTime (fun s => writeState p (c s) (r s) (d s)) :=
  polyPack hc (polyPack hr (polyPack ((polyPack hc hr).comp (polySize _)) hd))

private theorem polyWritten : IsPolyTime (afterFrame^[3]) :=
  (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame

private theorem polyWriteStep (p : Polynomial ℕ) {row : Bits → Bits}
    (hf : IsPolyTime row) : IsPolyTime (writeStep p row) := by
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hr := polyAfterFrame.comp polyFirstFrame
  have hn := polyWriteState p polyFirstFrame (hr.comp polyAfterFrame)
    (polyAppend polyWritten ((polyPack polyFirstFrame hr).comp hf))
  exact polyIte (hr.comp polyIsEmpty) hid
    (polyIte ((polyPair hid hn).comp polyLengthLe) hn hid)

private def rows (row : Bits → Bits) (ctx : Bits) : List Bits → Bits
  | [] => []
  | a :: ps => row (delimit ctx ++ frames (a :: ps)) ++ rows row ctx ps

private theorem writeStep_run (p : Polynomial ℕ) (row : Bits → Bits)
    (hb : ∀ s, (row s).length ≤ p.eval s.length) (ctx : Bits)
    (ps : List Bits) (done : Bits) (k : ℕ) (hk : ps.length ≤ k) :
    afterFrame^[3] ((writeStep p row)^[k] (writeState p ctx (frames ps) done)) =
      done ++ rows row ctx ps := by
  induction ps generalizing done k with
  | nil =>
    rw [Function.iterate_fixed (f := writeStep p row) (by simp [writeStep, writeState, frames])]
    simp [frames, Function.iterate_succ_apply, writeState, rows]
  | cons a ps ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have hframes : frames (a :: ps) = delimit a ++ frames ps := rfl
      let old := (delimit ctx ++ frames (a :: ps)).length
      let new := (delimit ctx ++ frames ps).length
      let chunk := row (delimit ctx ++ frames (a :: ps))
      have hn : new + 1 ≤ old := by
        simp [new, old, hframes]
      have hmono := Nat.mul_le_mul_left new (TM2Composition.eval_mono p (show new ≤ old by omega))
      have hspace : (Polynomial.X * p).eval new + chunk.length ≤
          (Polynomial.X * p).eval old := by
        simp only [Polynomial.eval_mul, Polynomial.eval_X]
        calc
          new * p.eval new + chunk.length ≤ new * p.eval old + p.eval old :=
            Nat.add_le_add hmono (hb _)
          _ = (new + 1) * p.eval old := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ old * p.eval old := Nat.mul_le_mul_right _ hn
      have hnext : (writeState p ctx (frames ps) (done ++ chunk)).length ≤
          (writeState p ctx (frames (a :: ps)) done).length := by
        simp only [writeState, List.length_append, length_delimit, List.length_replicate]
        simp only [new, old, List.length_append, length_delimit] at hspace
        have hlt : (frames ps).length ≤ (frames (a :: ps)).length := by simp [hframes]
        omega
      have hs : writeStep p row (writeState p ctx (frames (a :: ps)) done) =
          writeState p ctx (frames ps) (done ++ chunk) := by
        have hnonempty : (frames (a :: ps)).isEmpty = false := by
          cases a <;> simp [hframes, delimit]
        have htail : afterFrame (frames (a :: ps)) = frames ps := by
          rw [hframes, afterFrame_delimit]
        simp only [writeStep, writeState, firstFrame_delimit, afterFrame_delimit,
          Function.iterate_succ_apply, Function.iterate_zero_apply, hnonempty, Bool.false_eq_true,
          ite_false, htail, decide_eq_true_eq]
        exact ite_eq_left hnext
      rw [Function.iterate_succ_apply (writeStep p row), hs, ih _ _ (by simpa using hk), rows,
        List.append_assoc]

private theorem frame_count_le (ps : List Bits) : ps.length ≤ (frames ps).length := by
  simpa only [frames, List.flatMap_def] using length_le_length_flatten_delimit ps

private theorem polyRows {ctx : Bits → Bits} {ps : Bits → List Bits} (hc : IsPolyTime ctx)
    (hf : IsPolyTime fun s => frames (ps s)) {row : Bits → Bits} (hr : IsPolyTime row) :
    IsPolyTime fun s => rows row (ctx s) (ps s) := by
  obtain ⟨p, hp⟩ := hr.length_bound
  have hstep := (polyWriteStep p hr).iterate 0 fun s => by
    simp only [length_bitEncode_bits, writeStep, decide_eq_true_eq]
    split_ifs <;> omega
  have h := ((polyWriteState p hc hf (polyConst [])).comp hstep).comp polyWritten
  convert h using 2 with s
  have hn := frame_count_le (ps s)
  simpa only [Function.comp_apply, List.nil_append] using
    (writeStep_run p row hp (ctx s) (ps s) [] _ (by
      simp only [writeState, length_bitEncode_bits, List.length_append, length_delimit]
      omega)).symm

private def countBits (x : Bits) : Bits :=
  firstFrame (convF (scan (fun (_ : Unit) _ => ((), [true])) (fun _ => [false]) () x))

private theorem countBits_eq (x : Bits) : countBits x = encodeNat x.length := by
  have h : scan (fun (_ : Unit) _ => ((), [true])) (fun _ => [false]) () x =
      encodeE x.length [] := by
    induction x with
    | nil => rfl
    | cons b x ih =>
      simp only [scan, List.singleton_append, ih, encodeE, List.length_cons, List.replicate_succ]
      rfl
  rw [countBits, h, convF_encodeE, target]
  change firstFrame (delimit (bitEncode (x.length + 3 * ([] : List Edge).length)) ++ _) = _
  rw [firstFrame_delimit]
  rfl

private theorem polyCount {w : Bits → Bits} (hw : IsPolyTime w) :
    IsPolyTime fun s => encodeNat (w s).length := by
  have h : IsPolyTime countBits :=
    ((polyScan _ _ _).comp isPolyTime_convF).comp polyFirstFrame
  simpa only [Function.comp_def, countBits_eq] using hw.comp h

private theorem polyAdd {a b : Bits → ℕ} (ha : IsPolyTime fun s => encodeNat (a s))
    (hb : IsPolyTime fun s => encodeNat (b s)) :
    IsPolyTime fun s => encodeNat (a s + b s) := by
  simpa only [decode_encodeNat] using polyEncodeAdd ha hb

private theorem polyMul {a b : Bits → ℕ} (ha : IsPolyTime fun s => encodeNat (a s))
    (hb : IsPolyTime fun s => encodeNat (b s)) :
    IsPolyTime fun s => encodeNat (a s * b s) := by
  simpa only [decode_encodeNat] using polyEncodeMul ha hb

private theorem polyNat {w : Bits → Bits} (hw : IsPolyTime w) :
    IsPolyTime fun s => encodeNat (decodeNat (w s)) := by
  simpa only [Function.comp_def, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    using hw.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat

private theorem polyVertexColor {u : Bits → ℕ} (hu : IsPolyTime fun s => encodeNat (u s)) (a : ℕ) :
    IsPolyTime fun s => encodeNat (vertexColor (u s) a) :=
  polyAdd (polyAdd (polyConst _) (polyMul (polyConst _) hu)) (polyConst _)

private theorem polyEdgeColor {n u v : Bits → ℕ} (hn : IsPolyTime fun s => encodeNat (n s))
    (hu : IsPolyTime fun s => encodeNat (u s)) (hv : IsPolyTime fun s => encodeNat (v s)) (a : ℕ) :
    IsPolyTime fun s => encodeNat (edgeColor (n s) (u s, v s) a) :=
  polyAdd (polyConst _) (polyMul (polyConst _)
    (polyAdd (polyMul (polyConst _) (polyAdd (polyMul hu hn) hv)) (polyConst _)))

private theorem polyPalette {n : Bits → ℕ} (hn : IsPolyTime fun s => encodeNat (n s)) :
    IsPolyTime fun s => encodeNat (palette (n s)) :=
  polyAdd (polyConst _) (polyMul (polyConst _)
    (polyAdd (polyAdd hn (polyMul (polyMul (polyConst _) hn) hn)) (polyConst _)))

private def scored (guess : Bits) (b w : ℕ) : Bits :=
  delimit (delimit guess ++ (delimit (encodeNat b) ++ encodeNat w))

private theorem polyScored {g : Bits → Bits} (hg : IsPolyTime g) (b w : ℕ) :
    IsPolyTime fun s => scored (g s) b w :=
  (polyPack hg (polyConst _)).comp polyDelimit

private def triple (a b c : ℕ) (pad : Bits) : Bits :=
  delimit (encodeNat a) ++ (delimit (encodeNat b) ++ (delimit (encodeNat c) ++ pad))

private theorem polyTriple {a b c : Bits → ℕ} {pad : Bits → Bits}
    (ha : IsPolyTime fun s => encodeNat (a s)) (hb : IsPolyTime fun s => encodeNat (b s))
    (hc : IsPolyTime fun s => encodeNat (c s)) (hp : IsPolyTime pad) :
    IsPolyTime fun s => triple (a s) (b s) (c s) (pad s) :=
  polyPack ha (polyPack hb (polyPack hc hp))

private def vertexRow (s : Bits) : Bits :=
  let u := (afterFrame s).tail.length
  scored (triple (vertexColor u 0) (vertexColor u 1) (vertexColor u 2)
    (afterFrame (firstFrame s))) 0 1

private theorem polyVertexRow : IsPolyTime vertexRow := by
  have hu := polyCount (polyAfterFrame.comp polyTail)
  exact polyScored (polyTriple (polyVertexColor hu 0) (polyVertexColor hu 1)
    (polyVertexColor hu 2) (polyFirstFrame.comp polyAfterFrame)) 0 1

private def edgeRow (a : ℕ) (s : Bits) : Bits :=
  let ctx := firstFrame s
  let p := firstFrame (afterFrame s)
  let e := (decodeNat (firstFrame p), decodeNat (afterFrame p))
  scored (triple (vertexColor e.1 a) (vertexColor e.2 a)
    (edgeColor (decodeNat (firstFrame ctx)) e a) (afterFrame ctx)) 0 1

private theorem polyEdgeRow (a : ℕ) : IsPolyTime (edgeRow a) := by
  have hp := polyAfterFrame.comp polyFirstFrame
  have hu := polyNat (hp.comp polyFirstFrame)
  have hv := polyNat (hp.comp polyAfterFrame)
  have hn := polyNat (polyFirstFrame.comp polyFirstFrame)
  exact polyScored (polyTriple (polyVertexColor hu a) (polyVertexColor hv a)
    (polyEdgeColor hn hu hv a) (polyFirstFrame.comp polyAfterFrame)) 0 1

private def edgeRows (s : Bits) := edgeRow 0 s ++ (edgeRow 1 s ++ edgeRow 2 s)

private theorem polyEdgeRows : IsPolyTime edgeRows :=
  polyAppend (polyEdgeRow 0) (polyAppend (polyEdgeRow 1) (polyEdgeRow 2))

private theorem encode_zeros (t : ℕ) :
    bitEncode (List.replicate t (0 : ℕ)) = List.replicate t false := by
  induction t with
  | zero => rfl
  | succ t ih => rw [List.replicate_succ, bitEncode_cons, ih]; rfl

private theorem frames_replicate (n : ℕ) :
    frames (List.replicate n []) = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change false :: frames (List.replicate n []) = List.replicate (n + 1) false
    rw [ih, List.replicate_succ]

private theorem triple_encode (a b c t : ℕ) :
    triple a b c (List.replicate t false) = bitEncode ([a, b, c] ++ List.replicate t 0) := by
  simp only [List.cons_append, List.nil_append, bitEncode_cons, BinaryNatEncoding.bitEncode_nat,
    encode_zeros, triple]

private theorem scored_encode (g : List ℕ) (b w : ℕ) :
    scored (bitEncode g) b w = delimit (bitEncode (g, b, w)) := rfl

private theorem vertexRows_spec (ctx : Bits) (t n : ℕ)
    (hctx : afterFrame ctx = List.replicate t false) :
    rows vertexRow ctx (List.replicate n []) =
      bitEncode ((List.range n).reverse.map (fun u => probe t (vertexHead u))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, rows, ih, List.range_succ, List.reverse_append]
    simp only [List.reverse_singleton, List.singleton_append, List.map_cons, bitEncode_cons]
    congr 1
    have htail : (frames ([] :: List.replicate n [])).tail.length = n := by
      change (frames (List.replicate n [])).length = n
      rw [frames_replicate, List.length_replicate]
    simp only [vertexRow, firstFrame_delimit, afterFrame_delimit, htail, hctx,
      triple_encode, scored_encode]
    rfl

private theorem edgeRows_spec (n t : ℕ) (es : List Edge) :
    rows edgeRows (delimit (encodeNat n) ++ List.replicate t false) (es.map bitEncode) =
      bitEncode ((es.product (List.finRange 3)).map (fun (e, a) => probe t (edgeHead n e a))) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, rows, ih]
    rw [show (e :: es).product (List.finRange 3) =
      [(e, 0), (e, 1), (e, 2)] ++ es.product (List.finRange 3) by rfl]
    simp only [List.cons_append, List.nil_append, List.map_cons, bitEncode_cons]
    simp only [edgeRows, edgeRow, firstFrame_delimit, afterFrame_delimit, frames,
      List.flatMap_cons]
    have hpair : bitEncode e = delimit (encodeNat e.1) ++ encodeNat e.2 := rfl
    simp only [hpair, firstFrame_delimit, afterFrame_delimit, decode_encodeNat, triple_encode,
      scored_encode, List.append_assoc]
    rfl

private def edgeInput (w : Bits) := firstFrame (afterFrame (convF w))
private def vertexInput (w : Bits) := List.replicate (3 * w.length) false
private def padInput (w : Bits) :=
  List.replicate ((vertexInput w ++ (edgeInput w ++ (edgeInput w ++ edgeInput w))).length) false

private def emitInstance (w : Bits) : Bits :=
  let n := (vertexInput w).length
  let pad := padInput w
  let ctx := delimit (encodeNat n) ++ pad
  let es := (undelimitBlocks (edgeInput w)).getD []
  delimit (encodeNat (palette n)) ++ (delimit (encodeNat (3 + pad.length)) ++
    (scored ([false, false, false] ++ pad) 0 0 ++
      (scored (triple 1 1 1 pad) 3 0 ++
        (rows vertexRow ctx (List.replicate n []) ++ rows edgeRows ctx es))))

private theorem polyEmitInstance : IsPolyTime emitInstance := by
  have hv : IsPolyTime vertexInput := by
    have h : IsPolyTime (fun s : Bits => List.replicate s.length false) := by
      simpa only [Polynomial.eval_X] using polySize Polynomial.X
    convert polyAppend h (polyAppend h h) using 2 with s
    simp only [vertexInput, ← List.replicate_add]
    congr 1
    omega
  have he : IsPolyTime edgeInput := (isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame
  have hp : IsPolyTime padInput := by
    unfold padInput
    simpa only [Function.comp_def, Polynomial.eval_X] using
      (polyAppend hv (polyAppend he (polyAppend he he))).comp (polySize Polynomial.X)
  have hn := polyCount hv
  have hctx := polyPack hn hp
  have hvr := polyRows (ps := fun s => List.replicate (vertexInput s).length [])
    hctx (by simp only [frames_replicate, vertexInput, List.length_replicate]; exact hv)
    polyVertexRow
  have hframes (s : Bits) :
      frames ((undelimitBlocks (edgeInput s)).getD []) =
        if (undelimitBlocks (edgeInput s)).isSome then edgeInput s else [] := by
    cases h : undelimitBlocks (edgeInput s) with
    | none => simp [frames]
    | some ps =>
      have hh := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound h
      simpa [frames, List.flatMap_def] using hh.symm
  have her := polyRows hctx
    (show IsPolyTime fun s => frames ((undelimitBlocks (edgeInput s)).getD []) from by
      simp only [hframes]
      exact polyIte (he.comp polyUndelimitBlocksIsSome) he (polyConst [])) polyEdgeRows
  exact polyPack (polyPalette hn) (polyPack (polyAdd (polyConst _) (polyCount hp))
    (polyAppend (polyScored (polyAppend (polyConst _) hp) 0 0)
      (polyAppend (polyScored (polyTriple (polyConst _) (polyConst _) (polyConst _) hp) 3 0)
        (polyAppend hvr her))))

private theorem emitInstance_spec (n : ℕ) (es : List Edge) :
    emitInstance (encodeE n es) =
      bitEncode (instanceOf (3 * (encodeE n es).length) (GraphColoring.Hardness.gad n es)) := by
  let w := encodeE n es
  let es' := GraphColoring.Hardness.gad n es
  let m := 3 * w.length
  have he : edgeInput w = bitEncode es' := by
    rw [edgeInput, convF_encodeE, target]
    change firstFrame (afterFrame (delimit _ ++ (delimit (bitEncode es') ++ _))) = _
    simp
  have hp : padInput w = List.replicate (padding m es') false := by
    simp only [padInput, vertexInput, List.length_append, he, List.length_replicate, padding, m]
    congr 1
    omega
  have hd : (undelimitBlocks (edgeInput w)).getD [] = es'.map bitEncode := by
    rw [he]
    change (undelimitBlocks ((es'.map bitEncode).map delimit).flatten).getD [] = _
    rw [undelimitBlocks_flatten_delimit]
    rfl
  change emitInstance w = bitEncode (instanceOf m es')
  simp only [emitInstance, hp, hd, vertexInput, List.length_replicate]
  change _ = bitEncode (instanceOf (3 * w.length) es')
  rw [vertexRows_spec _ _ _ (afterFrame_delimit _ _), edgeRows_spec]
  change _ = delimit (encodeNat (palette m)) ++ (delimit (encodeNat (3 + padding m es')) ++
    bitEncode (zeroGuess _ :: pinGuess _ :: (_ ++ _)))
  rw [bitEncode_cons, bitEncode_cons]
  have happ (xs ys : List Guess) : bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
    simp only [bitEncode_eq_flatMap, List.flatMap_append]
  rw [happ]
  have hzero : List.replicate (3 + padding m es') false =
      [false, false, false] ++ List.replicate (padding m es') false := by
    rw [List.replicate_add]
    rfl
  rw [← hzero, ← encode_zeros (3 + padding m es'), triple_encode, scored_encode, scored_encode]
  rfl

private theorem graph_size (n : ℕ) (es : List Edge) :
    n + 3 * es.length ≤ 3 * (encodeE n es).length := by
  have hendpoints : 2 * es.length ≤ (edgeBits es).length := by
    induction es with
    | nil => exact Nat.zero_le _
    | cons e es ih =>
      change 2 * (es.length + 1) ≤
        (List.replicate e.1 true ++ false ::
          (List.replicate e.2 true ++ [false]) ++ edgeBits es).length
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      omega
  simp only [encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
  omega

/-- **SAT reduces to MASTERMIND SATISFIABILITY.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Stuckman and Zhang (2006), Theorem 2.1 (membership: a code
is checked against every guess; hardness: a reduction from VERTEX COVER). -/
public theorem satDec_polyManyOneRed_mastermindSatisfiability :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec mastermindSatisfiabilityDec := by
  refine ⟨emitInstance ∘ reduceCol, IsPolyTime.comp isPolyTime_reduceCol polyEmitInstance,
    fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  have hg := GraphColoring.Hardness.gad_good n es n le_rfl hb'
  let m := 3 * (encodeE n es).length
  have hs : EdgeBounds (n + 3 * es.length) (GraphColoring.Hardness.gad n es) :=
    fun e hem => ⟨(hg.2 e hem).2.1, (hg.2 e hem).2.2.1, (hg.2 e hem).2.2.2.1⟩
  have he : EdgeBounds m (GraphColoring.Hardness.gad n es) := fun e hem => by
    obtain ⟨hu, hv, hn⟩ := hs e hem
    exact ⟨hu.trans_le (graph_size n es), hv.trans_le (graph_size n es), hn⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, emitInstance_spec]
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true]
  simp only [mastermindSatisfiabilityDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hc : (edgeGraph n es).Colorable 3 ↔ ∃ c, ColProper c (GraphColoring.Hardness.gad n es) :=
    (GraphColoring.Hardness.colorable_target_iff hb).symm.trans
      (colorable_iff_exists_colProper hs)
  have hw := wellFormed_instanceOf hg.1 he
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨f, hf⟩ := hc.mp h
    exact ⟨hw, feasible_of_proper he hf⟩
  · rintro ⟨_, h⟩
    exact ⟨hb', hc.mpr (proper_of_feasible he h)⟩

end MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiability
