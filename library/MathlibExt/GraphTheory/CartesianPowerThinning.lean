/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.UnitDistanceCartesianPower
public import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Analysis.Complex.Exponential

/-!
# High-girth subgraphs of Cartesian powers

`SimpleGraph.exists_high_girth_cartesianPower` preserves the obstruction to three colors
in a subgraph of a sufficiently high power. A random edge sample simultaneously leaves
many monochromatic edges for every assignment and few short cycles. Removing one edge
per surviving short cycle therefore suffices.
-/

open Finset

namespace SimpleGraph
namespace Thinning

noncomputable section

variable {E C : Type*} [Fintype E] [Fintype C]

private def mass (p : ℝ) (ω : E → Bool) : ℝ := ∏ e, if ω e then p else 1 - p

private lemma mass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ω : E → Bool) :
    0 ≤ mass p ω :=
  prod_nonneg fun _ _ ↦ by split <;> linarith

variable [DecidableEq E]

/-- Compute a product moment by summing independently in each edge coordinate. -/
private lemma moment (p : ℝ) (s : Finset E) (f : Bool → ℝ) :
    ∑ ω : E → Bool, mass p ω * ∏ e ∈ s, f (ω e) = (p * f true + (1 - p) * f false) ^ #s := by
  let g (e : E) (b : Bool) := (if b then p else 1 - p) * (if e ∈ s then f b else 1)
  calc
    _ = ∑ ω : E → Bool, ∏ e, g e (ω e) := by
      apply sum_congr rfl
      intro ω _
      simp only [mass, g, prod_mul_distrib]
      rw [prod_ite_mem univ s (fun e ↦ f (ω e)), univ_inter]
    _ = ∏ e, ∑ b, g e b := (Fintype.prod_sum g).symm
    _ = ∏ e : E, if e ∈ s then p * f true + (1 - p) * f false else 1 := by
      apply prod_congr rfl
      intro e _
      by_cases he : e ∈ s <;> simp [g, he]
    _ = _ := by rw [prod_ite_mem, univ_inter, prod_const]

private lemma total_mass (p : ℝ) : ∑ ω : E → Bool, mass p ω = 1 := by
  simpa using moment p (∅ : Finset E) (fun _ ↦ 1)

private def score (N : ℕ) (s : Finset E) (ω : E → Bool) : ℝ :=
  2 ^ N * (1 / 2) ^ #{e ∈ s | ω e}

private lemma mean_score (N : ℕ) (p : ℝ) (s : Finset E) :
    ∑ ω, mass p ω * score N s ω = 2 ^ N * (1 - p / 2) ^ #s := by
  have h := moment p s (fun b ↦ if b then 1 / 2 else 1)
  have he : p * (1 / 2) + (1 - p) * 1 = 1 - p / 2 := by ring
  simp only [↓reduceIte, Bool.false_eq_true, he] at h
  rw [← h, mul_sum]
  apply sum_congr rfl
  intro ω _
  rw [← prod_filter (fun e ↦ ω e = true) (fun _ ↦ (1 / 2 : ℝ)), prod_const, score, mul_left_comm]

private lemma score_bound {N M : ℕ} {p : ℝ} (hp : p ≤ 1) (hM : 8 * (N : ℝ) ≤ p * M) :
    2 ^ N * (1 - p / 2) ^ M ≤ (2 * Real.exp (-4)) ^ N := by
  have h : 1 - p / 2 ≤ Real.exp (-p / 2) := by linarith [Real.add_one_le_exp (-p / 2)]
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (pow_le_pow_left₀ (by linarith) h M).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
  linarith

private lemma score_sum_bound {N : ℕ} (hN : 0 < N) :
    (3 : ℝ) ^ N * (2 * Real.exp (-4)) ^ N < 1 / 2 := by
  have h : (16 : ℝ) ≤ Real.exp 4 := by
    have h₁ : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h₂ := pow_le_pow_left₀ (by norm_num) h₁ 4
    rw [← Real.exp_nat_mul] at h₂
    norm_num at h₂
    exact h₂
  rw [← mul_pow]
  have ht : 3 * (2 * Real.exp (-4)) < 1 / 2 := by
    rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    linarith
  exact (pow_le_of_le_one (by positivity) (by linarith) hN.ne').trans_lt ht

private lemma mean_scores {N : ℕ} {p : ℝ} (hN : 0 < N) (hp : p ≤ 1)
    (hc : Fintype.card C = 3 ^ N) (A : C → Finset E) (hA : ∀ c, 8 * (N : ℝ) ≤ p * #(A c)) :
    ∑ ω, mass p ω * (∑ c, score N (A c) ω) < 1 / 2 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine lt_of_le_of_lt (sum_le_sum (g := fun _ ↦ (2 * Real.exp (-4)) ^ N) ?_) ?_
  · intro c _
    rw [mean_score]
    exact score_bound hp (hA c)
  · simpa [hc] using score_sum_bound hN

private def present (B : Finset (Finset E)) (ω : E → Bool) : Finset (Finset E) :=
  B.filter fun s ↦ ∀ e ∈ s, ω e = true

private lemma mean_present (p : ℝ) (B : Finset (Finset E)) (n : ℕ) (h : ∀ s ∈ B, #s = n) :
    ∑ ω, mass p ω * (#(present B ω) : ℝ) = #B * p ^ n := by
  unfold present
  simp_rw [← sum_boole, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _s ∈ B, p ^ n := by
      refine sum_congr rfl fun s hs ↦ ?_
      have hm := moment p s (fun b ↦ if b then 1 else 0)
      simp only [prod_boole, h s hs, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero,
        add_zero] at hm
      rw [← hm]
      refine sum_congr rfl fun ω _ ↦ ?_
      by_cases hw : ∀ e ∈ s, ω e = true <;> simp [hw]
    _ = _ := by simp

private lemma mean_present_sum (p : ℝ) (k : ℕ) (B : ℕ → Finset (Finset E))
    (hB : ∀ n, ∀ s ∈ B n, #s = n + 1) :
    ∑ ω, mass p ω * (∑ n ∈ range k, (#(present (B n) ω) : ℝ)) =
      ∑ n ∈ range k, #(B n) * p ^ (n + 1) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun n _ ↦ mean_present p _ _ (hB n)

/-- A single sample works for every color assignment. Count each short cycle only
when all its edges survive, and allow one deletion per such cycle. -/
private lemma good_sample {N : ℕ} {p : ℝ} (hN : 0 < N) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hc : Fintype.card C = 3 ^ N) (A : C → Finset E) (hA : ∀ c, 8 * (N : ℝ) ≤ p * #(A c))
    (k : ℕ) (B : ℕ → Finset (Finset E)) (hB : ∀ n, ∀ s ∈ B n, #s = n + 1)
    (hb : ∑ n ∈ range k, #(B n) * p ^ (n + 1) < (N : ℝ) / 2) :
    ∃ ω : E → Bool, (∀ c, N < #{e ∈ A c | ω e}) ∧
      ∑ n ∈ range k, #(present (B n) ω) < N := by
  let X (ω : E → Bool) := ∑ c, score N (A c) ω
  let Y (ω : E → Bool) := ∑ n ∈ range k, #(present (B n) ω)
  have hX : ∑ ω, mass p ω * X ω < 1 / 2 := mean_scores hN hp' hc A hA
  have hY : ∑ ω, mass p ω * (Y ω : ℝ) < (N : ℝ) / 2 := by
    simp only [Y, Nat.cast_sum, mean_present_sum p k B hB]
    exact hb
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have h : ∑ ω, mass p ω * (N * X ω + Y ω) < ∑ ω : E → Bool, mass p ω * (N : ℝ) := by
    simp_rw [mul_add, mul_left_comm (mass p _) (N : ℝ)]
    rw [sum_add_distrib, ← mul_sum, ← sum_mul, total_mass]
    linarith [mul_lt_mul_of_pos_left hX hNr]
  obtain ⟨ω, _, hw⟩ := exists_lt_of_sum_lt h
  have hw' := lt_of_mul_lt_mul_left hw (mass_nonneg hp hp' ω)
  have hpos (c : C) : 0 ≤ score N (A c) ω := by unfold score; positivity
  have hX0 : 0 ≤ X ω := sum_nonneg fun c _ ↦ hpos c
  refine ⟨ω, ?_, ?_⟩
  · intro c
    by_contra! hle
    have hs : 1 ≤ score N (A c) ω := by
      unfold score
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hle) (by positivity))
      rw [← mul_pow]
      norm_num
    have hx : 1 ≤ X ω := hs.trans (single_le_sum (fun i _ ↦ hpos i) (mem_univ c))
    linarith [mul_le_mul_of_nonneg_left hx hNr.le, Nat.cast_nonneg (α := ℝ) (Y ω)]
  · have hy : (Y ω : ℝ) < N := by linarith [mul_nonneg hNr.le hX0]
    exact_mod_cast hy

omit [Fintype C] in
private lemma delete_one {N : ℕ} (ω : E → Bool) (A : C → Finset E)
    (hA : ∀ c, N < #{e ∈ A c | ω e}) (k : ℕ) (B : ℕ → Finset (Finset E))
    (hB : ∀ n, ∀ s ∈ B n, #s = n + 1) (hb : ∑ n ∈ range k, #(present (B n) ω) < N) :
    ∃ S : Set E, (∀ c, ∃ e ∈ A c, e ∈ S) ∧ ∀ n < k, ∀ s ∈ B n, ¬ (s : Set E) ⊆ S := by
  let U := (range k).biUnion fun n ↦ present (B n) ω
  have hU : #U < N := card_biUnion_le.trans_lt hb
  have hne (s : U) : s.val.Nonempty := by
    obtain ⟨n, _, hs⟩ := mem_biUnion.mp s.property
    rw [← card_pos, hB n _ (mem_filter.mp hs).1]
    exact Nat.succ_pos _
  let D := U.attach.image fun s ↦ (hne s).choose
  have hD : #D < N := card_image_le.trans_lt (by rwa [card_attach])
  refine ⟨{e | ω e = true ∧ e ∉ D}, ?_, ?_⟩
  · intro c
    by_contra! hc
    have hs : {e ∈ A c | ω e} ⊆ D := by
      intro e he
      obtain ⟨ha, hw⟩ := mem_filter.mp he
      exact by_contra fun hd ↦ hc e ha ⟨hw, hd⟩
    exact (hA c).not_ge ((card_le_card hs).trans hD.le)
  · intro n hn s hs hsub
    have hsU : s ∈ U := mem_biUnion.mpr ⟨n, mem_range.mpr hn,
      mem_filter.mpr ⟨hs, fun e he ↦ (hsub he).1⟩⟩
    let t : U := ⟨s, hsU⟩
    exact (hsub (hne t).choose_spec).2 (mem_image.mpr ⟨t, mem_attach _ _, rfl⟩)

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

open scoped Classical in
/-- The final step to a prescribed endpoint costs no choice of neighbor. -/
private lemma walk_bound {D : ℕ} (hd : ∀ v, G.degree v ≤ D) (n : ℕ) (x y : V) :
    #(G.finsetWalkLength (n + 1) x y) ≤ D ^ n := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, card_le_one]
    intro p hp q hq
    rw [mem_finsetWalkLength_iff] at hp hq
    exact Walk.eq_of_length_le_one hp.le hq.le
  | succ n ih =>
    rw [finsetWalkLength, pow_succ']
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _w : G.neighborSet x, D ^ n := by
        refine sum_le_sum fun w _ ↦ ?_
        rw [card_map]
        exact ih w
      _ ≤ _ := by
        rw [sum_const, card_univ, card_neighborSet_eq_degree, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (hd x)

open scoped Classical in
private def cycles (n : ℕ) : Finset (Finset (Sym2 V)) :=
  univ.biUnion fun x : V ↦
    ((G.finsetWalkLength (n + 1) x x).filter Walk.IsCycle).image fun w ↦ w.edges.toFinset

private lemma cycles_size (n : ℕ) (s : Finset (Sym2 V)) (hs : s ∈ cycles G n) : #s = n + 1 := by
  classical
  obtain ⟨x, _, hs⟩ := mem_biUnion.mp hs
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hs
  obtain ⟨hw, hc⟩ := mem_filter.mp hw
  rw [List.toFinset_card_of_nodup hc.isCircuit.isTrail.edges_nodup, Walk.length_edges]
  exact mem_finsetWalkLength_iff.mp hw

open scoped Classical in
private lemma cycles_bound {D : ℕ} (hd : ∀ v, G.degree v ≤ D) (n : ℕ) :
    #(cycles G n) ≤ Fintype.card V * D ^ n := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _x : V, D ^ n := sum_le_sum fun x _ ↦
      card_image_le.trans ((card_filter_le _ _).trans (walk_bound G hd n x x))
    _ = _ := by simp

open scoped Classical in
private def monoEdges (c : V → Fin 3) : Finset (Sym2 V) :=
  univ.filter fun e ↦ e ∈ G.edgeSet ∧ (e.map c).IsDiag

private lemma restrict_edges (k : ℕ) (S : Set (Sym2 V))
    (hm : ∀ c, ∃ e ∈ monoEdges G c, e ∈ S)
    (hs : ∀ n < k, ∀ s ∈ cycles G n, ¬ (s : Set (Sym2 V)) ⊆ S) :
    ∃ H ≤ G, (k : ℕ∞) ≤ H.egirth ∧ ¬ H.Colorable 3 := by
  classical
  let H := fromEdgeSet (G.edgeSet ∩ S)
  have hle : H ≤ G := (fromEdgeSet_mono Set.inter_subset_left).trans_eq G.fromEdgeSet_edgeSet
  refine ⟨H, hle, le_egirth.mpr ?_, ?_⟩
  · intro x w hw
    suffices k ≤ w.length by exact_mod_cast this
    by_contra! hlen
    have h3 := hw.isCircuit.three_le_length
    apply hs (w.length - 1) (by omega) w.edges.toFinset
    · refine mem_biUnion.mpr ⟨x, mem_univ _, mem_image.mpr ⟨w.mapLe hle, ?_, ?_⟩⟩
      · refine mem_filter.mpr ⟨mem_finsetWalkLength_iff.mpr ?_, hw.mapLe hle⟩
        rw [Walk.length_mapLe]
        omega
      · rw [Walk.edges_mapLe_eq_edges]
    · intro e he
      have hh := w.edges_subset_edgeSet (List.mem_toFinset.mp he)
      unfold H at hh
      rw [edgeSet_fromEdgeSet] at hh
      exact hh.1.2
  · rintro ⟨c⟩
    obtain ⟨e, he, heS⟩ := hm c
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨ha, hd⟩ := (mem_filter.mp he).2
      have hxy := (G.mem_edgeSet).mp ha
      exact c.valid ((fromEdgeSet_adj _).mpr ⟨⟨ha, heS⟩, hxy.ne⟩)
        (Sym2.mk_isDiag_iff.mp hd)

open scoped Classical in
private lemma power_degree (d : ℕ) (x : Fin d → V) :
    (G.cartesianPower d).degree x ≤ d * Fintype.card V := by
  let step (p : Fin d × V) := Function.update x p.1 p.2
  rw [← card_neighborFinset_eq_degree]
  have hs : (G.cartesianPower d).neighborFinset x ⊆ univ.image step := by
    intro y hy
    obtain ⟨i, _, he⟩ := (mem_neighborFinset _ _ _).mp hy
    refine mem_image.mpr ⟨(i, y i), mem_univ _, ?_⟩
    funext j
    by_cases h : j = i
    · subst j
      simp [step]
    · exact (Function.update_of_ne h _ _).trans (he j h)
  exact (card_le_card hs).trans (card_image_le.trans (by simp))

omit [Fintype V] in
/-- An unordered edge of a coordinate line determines the line. Given the original
letter as well, one can recover the word from which the line was chosen. -/
private lemma recover {d : ℕ} {x y : Fin d → V} {i j : Fin d} {a b a' b' : V}
    (hab : a ≠ b) (he : s(Function.update x i a, Function.update x i b) =
      s(Function.update y j a', Function.update y j b')) (hl : x i = y j) : i = j ∧ x = y := by
  have hij : i = j := by
    by_contra hn
    apply hab
    rcases Sym2.eq_iff.mp he with ⟨h, h'⟩ | ⟨h, h'⟩ <;> {
      have ha := congrFun h i
      have hb := congrFun h' i
      simp [Function.update_of_ne hn] at ha hb
      exact ha.trans hb.symm
    }
  subst j
  refine ⟨rfl, ?_⟩
  funext t
  by_cases ht : t = i
  · exact ht ▸ hl
  · rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨h, _⟩ <;>
      simpa [Function.update_of_ne ht] using congrFun h t

private lemma power_mono (hG : ¬ G.Colorable 3) (d : ℕ) (c : (Fin d → V) → Fin 3) :
    d * Fintype.card (Fin d → V) ≤ Fintype.card V * #(monoEdges (G.cartesianPower d) c) := by
  classical
  have hline (i : Fin d) (x : Fin d → V) :
      ∃ a b, G.Adj a b ∧ c (Function.update x i a) = c (Function.update x i b) := by
    by_contra! h
    exact hG ⟨Coloring.mk (fun a ↦ c (Function.update x i a)) (fun {a b} ↦ h a b)⟩
  choose a b hab hc using hline
  let edge (i : Fin d) (x : Fin d → V) :=
    s(Function.update x i (a i x), Function.update x i (b i x))
  have hm (i : Fin d) (x : Fin d → V) : edge i x ∈ monoEdges (G.cartesianPower d) c := by
    refine mem_filter.mpr ⟨mem_univ _, (mem_edgeSet _).mpr ?_, Sym2.mk_isDiag_iff.mpr (hc i x)⟩
    refine ⟨i, ?_, ?_⟩
    · simpa using hab i x
    · intro j hj
      simp [Function.update_of_ne hj]
  let f : (Fin d × (Fin d → V)) → V × ↥(monoEdges (G.cartesianPower d) c) :=
    fun ⟨i, x⟩ ↦ (x i, ⟨edge i x, hm i x⟩)
  have hf : Function.Injective f := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    obtain ⟨hi, hx⟩ := recover (hab i x).ne (show edge i x = edge j y from
      congrArg Subtype.val (congrArg Prod.snd h)) (congrArg Prod.fst h)
    exact Prod.ext hi hx
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective f hf

private def budget (m k : ℕ) : ℕ := ∑ n ∈ range k, (m * (8 * m)) ^ n * (8 * m)

open scoped Classical in
private lemma cycle_sum_bound (m d k : ℕ) (hd : 2 * budget m k < d)
    (hg : ∀ v, G.degree v ≤ d * m) (hN : 0 < Fintype.card V) :
    ∑ n ∈ range k, #(cycles G n) * ((8 * m : ℝ) / d) ^ (n + 1) < (Fintype.card V : ℝ) / 2 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  calc
    _ ≤ ∑ n ∈ range k, (Fintype.card V : ℝ) / d * ((m * (8 * m : ℝ)) ^ n * (8 * m)) := by
      refine sum_le_sum fun n _ ↦ ?_
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cycles_bound G hg n))
        (by positivity : 0 ≤ ((8 * m : ℝ) / d) ^ (n + 1))).trans_eq ?_
      push_cast
      rw [pow_succ, div_pow, mul_pow, mul_pow]
      field_simp
      ring
    _ = (Fintype.card V : ℝ) / d * budget m k := by
      rw [← mul_sum, budget]
      push_cast
      rfl
    _ < _ := by
      have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hN
      have h : 2 * (budget m k : ℝ) < d := by exact_mod_cast hd
      field_simp
      linarith

end
end Thinning

open Thinning in
/-- **Thinning a Cartesian power.** For every finite graph that is not three-colorable
and every `k`, some Cartesian power has a spanning subgraph of extended girth at least
`k` that is still not three-colorable. -/
public theorem exists_high_girth_cartesianPower {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : ¬ G.Colorable 3) (k : ℕ) :
    ∃ d, ∃ H ≤ G.cartesianPower d, (k : ℕ∞) ≤ H.egirth ∧ ¬ H.Colorable 3 := by
  classical
  let := Fintype.ofFinite V
  have hV : Nonempty V := by
    by_contra! h
    exact hG ⟨Coloring.mk (fun _ ↦ 0) (fun {x _} _ ↦ isEmptyElim x)⟩
  let m := Fintype.card V
  let d := 2 * budget m k + 8 * m + 1
  let N := Fintype.card (Fin d → V)
  let p := (8 * m : ℝ) / d
  have hd : 2 * budget m k < d := by unfold d; omega
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := by
    unfold p
    rw [div_le_one hd']
    exact_mod_cast (by unfold d; omega : 8 * m ≤ d)
  have hN : 0 < N := Fintype.card_pos
  have hA (c : (Fin d → V) → Fin 3) : 8 * (N : ℝ) ≤ p * #(monoEdges (G.cartesianPower d) c) := by
    have hm : (d : ℝ) * N ≤ m * (#(monoEdges (G.cartesianPower d) c) : ℝ) := by
      exact_mod_cast power_mono G hG d c
    unfold p
    rw [div_mul_eq_mul_div, le_div_iff₀ hd']
    linarith
  have hc : Fintype.card ((Fin d → V) → Fin 3) = 3 ^ N := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hb := cycle_sum_bound _ m d k hd (power_degree G d) hN
  obtain ⟨ω, hω, hω'⟩ := good_sample hN hp hp' hc _ hA k _ (cycles_size _) hb
  obtain ⟨S, hm, hs⟩ := delete_one ω _ hω k _ (cycles_size _) hω'
  exact ⟨d, restrict_edges _ k S hm hs⟩

end SimpleGraph
