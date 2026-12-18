/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ZeroForcingNumberDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.EdgeListCheck
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolyTimeKit.NatBasic
import CSLibExt.Computability.Complexity.PolyTimeKit.RawFrames
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameRows
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# ZERO FORCING NUMBER belongs to NP

A certificate lists, for each vertex `v` outside a zero forcing set `S`, a triple `(v, t, u)`: the
vertex, a stage `t` and a neighbor `u` that forces `v`. The check `check i c` asks that the
instance `(n, E, K)` is well formed, that the vertices of the triples are distinct, that
`n ≤ K + |c|`, and that for each triple `(v, t, u)` the vertices `u` and `v` are joined by an edge,
and every triple of `u`, or of a neighbor of `u` other than `v`, has a stage below `t`. The set `S`
is not listed: it is the set of the vertices below `n` that have no triple. Since `n` is written in
binary, listing `S` could take exponentially many entries, while every vertex outside `S` is an
endpoint of an edge.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance and the
  zero forcing set of the vertices below `n` that have no triple, which has at most `K` vertices;
  conversely, a well-formed instance with a zero forcing set `S` of at most `K` vertices passes
  the certificate whose stages rank the rounds of forcing in which the vertices outside `S` turn
  black (`Stage`).
* The certificate is short: it has at most `2 |E|` triples, and at most `40 (|x| + 1)²` bits on an
  encoding `x` (`length_certificate_le`).
* `verify`: the check on bit strings. Well-formedness is the check of the GRAPH COLORING verifier
  on the instance `(n, E, n)` with the edges as their own colors (`ok_self_iff`,
  `GraphColoring.Verification.isPolyTime_gcCheck`). The triples are read with the polynomial-time
  loops over frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`, comparing vertices and
  stages by the values of their binary payloads; the vertices are distinct when no canonical code
  of a vertex occurs twice (`Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`); and
  `|c|` is the number of frames of the certificate (`Cslib.Complexity.PolyTimeKit.frameCount`).
  `checkRaw_eq` relates the check on bit strings to `check`, and `polyVerify` makes the verifier
  polynomial-time.
* `zeroForcingNumber_mem_NP`: ZERO FORCING NUMBER belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ZeroForcingNumber

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolyTimeKit (frameCount flatMapFrames_eq polyFlatMapFrames)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.ComplexityTheory.PolyTime (decodeNat_of_decode)
open GraphColoring.EdgeListCheck (oneColorPerVertex joinsRaw)

/-! ### The check on decoded instances -/

/-- The certificate: a triple `(v, t, u)` for each vertex `v` outside the zero forcing set, with
its stage `t` and the vertex `u` that forces it. -/
private abbrev Certificate := List (ℕ × ℕ × ℕ)

/-- `(u, v)` or `(v, u)` is an entry of the edge list `E`. -/
private def edgeIn (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  decide ((u, v) ∈ E ∨ (v, u) ∈ E)

/-- Every triple of the vertex `w` has a stage below `t`. -/
private def settled (c : Certificate) (w t : ℕ) : Bool :=
  c.all fun d => !decide (d.1 = w) || decide (d.2.1 < t)

/-- The conditions of an edge `e` for a triple `(v, t, u)`: when `e` joins `u` to a vertex other
than `v`, every triple of that vertex has a stage below `t`. -/
private def edgeCond (c : Certificate) (v t u : ℕ) (e : ℕ × ℕ) : Bool :=
  (!(decide (e.1 = u) && !decide (e.2 = v)) || settled c e.2 t) &&
    (!(decide (e.2 = u) && !decide (e.1 = v)) || settled c e.1 t)

/-- A triple `(v, t, u)`: an edge joins `u` and `v`, and every triple of `u`, or of a neighbor of
`u` other than `v`, has a stage below `t`. -/
private def entryOk (E : List (ℕ × ℕ)) (c : Certificate) (d : ℕ × ℕ × ℕ) : Bool :=
  edgeIn E d.2.2 d.1 && settled c d.2.2 d.2.1 && E.all (edgeCond c d.1 d.2.1 d.2.2)

/-- The check of a certificate against a decoded instance. -/
private def check (i : GraphColoringInstance) (c : Certificate) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 i.2.1 && c.all (entryOk i.2.1 c) &&
    decide (c.map Prod.fst).Nodup && decide (i.1 ≤ i.2.2 + c.length)

/-! ### Well-formedness through the GRAPH COLORING check -/

/-- With the edges as their own colors and `n` colors, the GRAPH COLORING check says exactly that
the instance is well formed. -/
private theorem ok_self_iff (n K : ℕ) (E : List (ℕ × ℕ)) :
    GraphColoring.Verification.ok n n E E = true ↔ GraphColoring.WellFormed (n, E, K) := by
  have hrecs : GraphColoring.Verification.recs E E = E.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa using GraphColoring.Verification.recs_map E id
  have hpair : ∀ e f : ℕ × ℕ,
      GraphColoring.Verification.pairOk (e.1, e.2, e.1, e.2) (f.1, f.2, f.1, f.2) = true ↔
        e ≠ f ∧ e ≠ f.swap := by
    intro e f
    rw [GraphColoring.Verification.pairOk_iff]
    obtain ⟨e₁, e₂⟩ := e
    obtain ⟨f₁, f₂⟩ := f
    simp only [ne_eq, Prod.mk.injEq, Prod.swap_prod_mk]
    tauto
  have hsymm : ∀ e f : ℕ × ℕ, (e ≠ f ∧ e ≠ f.swap) → (f ≠ e ∧ f ≠ e.swap) := by
    rintro e f ⟨h₁, h₂⟩
    refine ⟨Ne.symm h₁, fun h => h₂ ?_⟩
    rw [h, Prod.swap_swap]
  simp only [GraphColoring.Verification.ok, hrecs, Bool.and_eq_true, beq_self_eq_true,
    Bool.true_and, List.all_map, List.all_eq_true, Function.comp_apply,
    GraphColoring.Verification.single_iff, GraphColoring.Verification.allPairs_iff,
    List.pairwise_map, hpair, GraphColoring.WellFormed]
  have hnK : (n == 0 || n != 0) = true := by cases n <;> rfl
  simp only [hnK, true_and]
  constructor
  · rintro ⟨hs, hp⟩
    refine ⟨hp.imp fun h => h.1, fun e he => ⟨(hs e he).1, (hs e he).2.1, (hs e he).2.2.2.2.1,
      fun hr => ?_⟩⟩
    by_cases heq : (e.2, e.1) = e
    · exact (hs e he).2.2.2.2.1 (Prod.ext_iff.mp heq).1.symm
    · have : Std.Symm fun a b : ℕ × ℕ => a ≠ b ∧ a ≠ b.swap := ⟨fun a b h => hsymm a b h⟩
      exact (hp.forall hr he heq).2 rfl
  · rintro ⟨hnd, hs⟩
    refine ⟨fun e he => ⟨(hs e he).1, (hs e he).2.1, (hs e he).1, (hs e he).2.1, (hs e he).2.2.1,
      (hs e he).2.2.1⟩, ?_⟩
    refine (List.Nodup.pairwise_of_forall_ne hnd fun e he f hf hef => ?_)
    refine ⟨hef, fun h => (hs f hf).2.2.2 ?_⟩
    rw [show (f.2, f.1) = f.swap from rfl, ← h]
    exact he

/-! ### Soundness -/

private theorem settled_iff (c : Certificate) (w t : ℕ) :
    settled c w t = true ↔ ∀ d ∈ c, d.1 = w → d.2.1 < t := by
  simp only [settled, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  exact forall₂_congr fun d _ => by tauto

private theorem edgeCond_iff (c : Certificate) (v t u : ℕ) (e : ℕ × ℕ) :
    edgeCond c v t u e = true ↔ (e.1 = u → e.2 ≠ v → settled c e.2 t = true) ∧
      (e.2 = u → e.1 ≠ v → settled c e.1 t = true) := by
  simp only [edgeCond, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false', decide_eq_true_eq]
  tauto

private theorem graph_adj_iff {i : GraphColoringInstance} (a b : Fin i.1) :
    (Graph i).Adj a b ↔ a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ i.2.1 ∨ ((b : ℕ), (a : ℕ)) ∈ i.2.1) := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

/-- **Soundness.** A passing certificate gives a well-formed instance with a zero forcing set of at
most `K` vertices: the vertices below `n` that have no triple. -/
private theorem check_sound {i : GraphColoringInstance} {c : Certificate}
    (h : check i c = true) : GraphColoring.WellFormed i ∧ ZeroForcingNumberFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hok, hent⟩, hnd⟩, hcount⟩ := h
  have hwf : GraphColoring.WellFormed (n, E, K) := (ok_self_iff n K E).mp hok
  have hedge (d : ℕ × ℕ × ℕ) (hd : d ∈ c) :
      d.2.2 < n ∧ d.1 < n ∧ d.2.2 ≠ d.1 ∧ ((d.2.2, d.1) ∈ E ∨ (d.1, d.2.2) ∈ E) := by
    have he : (d.2.2, d.1) ∈ E ∨ (d.1, d.2.2) ∈ E := of_decide_eq_true (by
      have := hent d hd
      simp only [entryOk, Bool.and_eq_true] at this
      exact this.1.1)
    rcases he with he | he
    · obtain ⟨h₁, h₂, h₃, -⟩ := hwf.2 _ he
      exact ⟨h₁, h₂, h₃, Or.inl he⟩
    · obtain ⟨h₁, h₂, h₃, -⟩ := hwf.2 _ he
      exact ⟨h₂, h₁, Ne.symm h₃, Or.inr he⟩
  let V := c.map Prod.fst
  let S : Finset (Fin n) := Finset.univ.filter fun x => (x : ℕ) ∉ V
  refine ⟨hwf, S, ?_, ?_⟩
  · -- `S` has `n - |c|` vertices.
    have hV : (Finset.univ.filter fun x : Fin n => (x : ℕ) ∈ V).card = c.length := by
      have hmap : (Finset.univ.filter fun x : Fin n => (x : ℕ) ∈ V).map Fin.valEmbedding =
          V.toFinset := by
        ext y
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply, List.mem_toFinset]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hx
        · intro hy
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
          exact ⟨⟨d.1, (hedge d hd).2.1⟩, hy, rfl⟩
      rw [← Finset.card_map, hmap, List.toFinset_card_of_nodup hnd, List.length_map]
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun x : Fin n => (x : ℕ) ∈ V)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    change (Finset.univ.filter fun x : Fin n => ¬(x : ℕ) ∈ V).card ≤ K
    omega
  · -- Every vertex is forced, by strong induction on the stages of the triples.
    have key : ∀ t (x : Fin n), (∀ d ∈ c, d.1 = (x : ℕ) → d.2.1 < t) →
        Forced (Graph (n, E, K)) S x := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro x hx
        by_cases hS : x ∈ S
        · exact Forced.init hS
        · have hxV : (x : ℕ) ∈ V := by simpa [S] using hS
          obtain ⟨d, hd, hdx⟩ := List.mem_map.mp hxV
          obtain ⟨hu, -, huv, hE⟩ := hedge d hd
          have hok' := hent d hd
          simp only [entryOk, Bool.and_eq_true, List.all_eq_true] at hok'
          obtain ⟨⟨-, hsu⟩, hall⟩ := hok'
          have htd := hx d hd hdx
          let u : Fin n := ⟨d.2.2, hu⟩
          have hadj : (Graph (n, E, K)).Adj u x := by
            rw [graph_adj_iff]
            refine ⟨fun h => huv ((congrArg Fin.val h).trans hdx.symm), ?_⟩
            rw [← hdx]
            exact hE
          refine Forced.force (ih _ htd u fun d' hd' h' => (settled_iff c _ _).mp hsu d' hd' h')
            hadj fun w hw hwx => ih _ htd w fun d' hd' h' => ?_
          rw [graph_adj_iff] at hw
          obtain ⟨huw, hw | hw⟩ := hw
          · have hc := (edgeCond_iff c _ _ _ _).mp (hall _ hw)
            refine (settled_iff c _ _).mp (hc.1 rfl fun h => hwx ?_) d' hd' h'
            exact Fin.ext (h.trans hdx)
          · have hc := (edgeCond_iff c _ _ _ _).mp (hall _ hw)
            refine (settled_iff c _ _).mp (hc.2 rfl fun h => hwx ?_) d' hd' h'
            exact Fin.ext (h.trans hdx)
    intro x
    exact key ((c.map fun d => d.2.1).sum + 1) x fun d hd _ =>
      Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem hd))

/-! ### Completeness -/

/-- The vertices that are black after `k` rounds of forcing started from `S`. -/
private def Stage {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ → Fin n → Prop
  | 0, v => v ∈ S
  | k + 1, v => Stage G S k v ∨
      ∃ u, Stage G S k u ∧ G.Adj u v ∧ ∀ w, G.Adj u w → w ≠ v → Stage G S k w

private theorem Stage.mono {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {k : ℕ}
    {v : Fin n} (h : Stage G S k v) : ∀ j, Stage G S (k + j) v
  | 0 => h
  | j + 1 => Or.inl (Stage.mono h j)

private theorem Stage.mono_le {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {k k' : ℕ}
    {v : Fin n} (h : Stage G S k v) (hk : k ≤ k') : Stage G S k' v := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact Stage.mono h j

/-- A forced vertex is black after finitely many rounds. -/
private theorem exists_stage {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {v : Fin n}
    (h : Forced G S v) : ∃ k, Stage G S k v := by
  classical
  induction h with
  | init hv => exact ⟨0, hv⟩
  | @force u v _ hadj _ ihu ihw =>
    obtain ⟨a, ha⟩ := ihu
    let b : Fin n → ℕ := fun w =>
      if hw : G.Adj u w ∧ w ≠ v then Classical.choose (ihw w hw.1 hw.2) else 0
    refine ⟨a + Finset.univ.sum b + 1, Or.inr ⟨u, ha.mono_le (by omega), hadj, fun w hw hwv => ?_⟩⟩
    have hb : b w = Classical.choose (ihw w hw hwv) := by simp [b, hw, hwv]
    have hspec := Classical.choose_spec (ihw w hw hwv)
    rw [← hb] at hspec
    refine hspec.mono_le ?_
    have : b w ≤ Finset.univ.sum b :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
    omega

/-- The triples `(x, r x, f x)` of the vertices `x` of a list `L`, for a rank `r` and a forcer
`f`. -/
private def certificateOf {n : ℕ} (L : List (Fin n)) (r : Fin n → ℕ) (f : Fin n → Fin n) :
    Certificate :=
  L.map fun x : Fin n => ((x : ℕ), r x, (f x : ℕ))

/-- **Completeness.** A well-formed instance with a zero forcing set of at most `K` vertices
passes a certificate with at most `2 |E|` triples, whose vertices are below `n` and whose stages
are at most `2 |E|`. -/
private theorem check_complete {i : GraphColoringInstance} (hw : GraphColoring.WellFormed i)
    (hf : ZeroForcingNumberFeasible i) :
    ∃ c : Certificate, check i c = true ∧ c.length ≤ 2 * i.2.1.length ∧
      ∀ d ∈ c, d.1 < i.1 ∧ d.2.1 < 2 * i.2.1.length + 1 ∧ d.2.2 < i.1 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨S, hcard, hforced⟩ := hf
  dsimp only at hcard ⊢
  let G := Graph (n, E, K)
  have hreach (x : Fin n) : ∃ k, Stage G S k x := exists_stage (hforced x)
  let k : Fin n → ℕ := fun x => Nat.find (hreach x)
  -- A vertex outside `S` has a forcer at the round before its own.
  have hforcer (x : Fin n) : ∃ u, x ∉ S → (Stage G S (k x - 1) u ∧ G.Adj u x ∧
      ∀ w, G.Adj u w → w ≠ x → Stage G S (k x - 1) w) := by
    by_cases hx : x ∈ S
    · exact ⟨x, fun h => absurd hx h⟩
    · have hk := Nat.find_spec (hreach x)
      have hk0 : k x ≠ 0 := by
        intro h0
        have : Stage G S 0 x := h0 ▸ hk
        exact hx this
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hmin : ¬Stage G S j x := Nat.find_min (hreach x) (by
        change j < k x
        omega)
      have hk' : Stage G S (j + 1) x := by
        have : k x = j + 1 := hj
        rw [← this]
        exact hk
      rcases hk' with h | ⟨u, hu, hadj, hw'⟩
      · exact absurd h hmin
      · refine ⟨u, fun _ => ?_⟩
        have : k x - 1 = j := by omega
        rw [this]
        exact ⟨hu, hadj, hw'⟩
  choose f hfspec using hforcer
  -- A vertex that is black after round `j` and lies outside `S` was reached by round `j`.
  have hk_le (y : Fin n) (j : ℕ) (hy : Stage G S j y) : k y ≤ j := Nat.find_le hy
  let T : Finset (Fin n) := Finset.univ.filter fun x => x ∉ S
  let r : Fin n → ℕ := fun x => (T.filter fun z => k z < k x).card
  have hr_lt (y x : Fin n) (hy : y ∉ S) (hyx : k y < k x) : r y < r x := by
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset fun z hz => ?_).mpr ⟨y, ?_, ?_⟩
    · simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans hyx⟩
    · simp [T, hy, hyx]
    · simp
  have hk_pos (x : Fin n) (hx : x ∉ S) : 0 < k x := by
    refine Nat.pos_of_ne_zero fun h0 => hx ?_
    have hk := Nat.find_spec (hreach x)
    have : Stage G S 0 x := by
      have h0' : Nat.find (hreach x) = 0 := h0
      rw [h0'] at hk
      exact hk
    exact this
  -- A vertex reached in the round before that of `x` has a smaller rank than `x`.
  have hbefore (x y : Fin n) (hx : x ∉ S) (hy : y ∉ S) (h : Stage G S (k x - 1) y) : r y < r x :=
    hr_lt y x hy (by have := hk_le y _ h; have := hk_pos x hx; omega)
  let L := T.toList
  have hL (x : Fin n) : x ∈ L ↔ x ∉ S := by simp [L, T]
  have hLnd : L.Nodup := Finset.nodup_toList T
  have hT : T.card + S.card = n := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun x : Fin n => x ∈ S)
    have hS : (Finset.univ.filter fun x : Fin n => x ∈ S) = S := by ext; simp
    rw [hS, Finset.card_univ, Fintype.card_fin] at hsum
    change S.card + T.card = n at hsum
    omega
  -- Every vertex outside `S` is an endpoint of an edge.
  have hend (x : Fin n) (hx : x ∉ S) : (x : ℕ) ∈ E.flatMap fun e => [e.1, e.2] := by
    obtain ⟨-, hadj, -⟩ := hfspec x hx
    obtain ⟨-, he | he⟩ := (graph_adj_iff (i := (n, E, K)) _ _).mp hadj
    · exact List.mem_flatMap.mpr ⟨_, he, by simp⟩
    · exact List.mem_flatMap.mpr ⟨_, he, by simp⟩
  have hTlen : T.card ≤ 2 * E.length := by
    have hsub : (L.map Fin.val).Subperm (E.flatMap fun e => [e.1, e.2]) := by
      refine (hLnd.map Fin.val_injective).subperm fun v hv => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact hend x ((hL x).mp hx)
    have h₁ := hsub.length_le
    have h₂ : (E.flatMap fun e => [e.1, e.2]).length = 2 * E.length := by
      simp [List.length_flatMap, mul_comm]
    rw [List.length_map, Finset.length_toList] at h₁
    omega
  have hmem (d : ℕ × ℕ × ℕ) (hd : d ∈ certificateOf L r f) :
      ∃ x ∈ L, d = ((x : ℕ), r x, (f x : ℕ)) := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    exact ⟨x, hx, rfl⟩
  -- The triples of a vertex `y` outside `S` that is reached before `x` have a smaller stage.
  have hsettled (x y : Fin n) (hx : x ∉ S) (h : Stage G S (k x - 1) y) :
      settled (certificateOf L r f) y (r x) = true := by
    rw [settled_iff]
    intro d hd hdy
    obtain ⟨z, hz, rfl⟩ := hmem d hd
    have hzy : z = y := Fin.ext hdy
    subst hzy
    exact hbefore x z hx ((hL z).mp hz) h
  refine ⟨certificateOf L r f, ?_, ?_, fun d hd => ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨(ok_self_iff n K E).mpr hw, fun d hd => ?_⟩, ?_⟩, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hmem d hd
      have hxS := (hL x).mp hx
      obtain ⟨hfu, hadj, hfw⟩ := hfspec x hxS
      simp only [entryOk, Bool.and_eq_true, List.all_eq_true]
      refine ⟨⟨?_, hsettled x (f x) hxS hfu⟩, fun e he => (edgeCond_iff _ _ _ _ _).mpr ⟨?_, ?_⟩⟩
      · obtain ⟨-, h⟩ := (graph_adj_iff (i := (n, E, K)) _ _).mp hadj
        exact decide_eq_true h
      · intro he1 he2
        have hlt := (hw.2 e he).2.1
        refine hsettled x ⟨e.2, hlt⟩ hxS (hfw _ ?_ fun h => he2 (congrArg Fin.val h))
        rw [graph_adj_iff]
        refine ⟨fun h => (hw.2 e he).2.2.1 ?_, Or.inl ?_⟩
        · rw [he1]
          exact congrArg Fin.val h
        · rw [← he1]
          exact he
      · intro he1 he2
        have hlt := (hw.2 e he).1
        refine hsettled x ⟨e.1, hlt⟩ hxS (hfw _ ?_ fun h => he2 (congrArg Fin.val h))
        rw [graph_adj_iff]
        refine ⟨fun h => (hw.2 e he).2.2.1 ?_, Or.inr ?_⟩
        · rw [he1]
          exact (congrArg Fin.val h).symm
        · rw [← he1]
          exact he
    · simp only [certificateOf, List.map_map, Function.comp_def]
      exact hLnd.map Fin.val_injective
    · simp only [certificateOf, List.length_map, L, Finset.length_toList]
      omega
  · simp only [certificateOf, List.length_map, L, Finset.length_toList]
    exact hTlen
  · obtain ⟨x, -, rfl⟩ := hmem d hd
    refine ⟨x.isLt, ?_, (f x).isLt⟩
    have : r x ≤ T.card := Finset.card_filter_le _ _
    change r x < _
    omega

/-! ### The certificate is short -/

-- A decoded binary natural has at most one bit more than its raw payload.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- A list of triples of naturals with at most `b` bits each has at most `10 b + 5` bits per entry.
private theorem length_encode_triples_le (c : Certificate) (b : ℕ)
    (h : ∀ d ∈ c, d.1.size ≤ b ∧ d.2.1.size ≤ b ∧ d.2.2.size ≤ b) :
    (bitEncode c).length ≤ c.length * (10 * b + 5) := by
  induction c with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons d c ih =>
    have hd := h d (by simp)
    have hc := ih fun d' hd' => h d' (by simp [hd'])
    change (delimit (bitEncode d) ++ bitEncode c).length ≤ _
    have he : (bitEncode d).length = 2 * d.1.size + 1 + (2 * d.2.1.size + d.2.2.size + 1) := by
      change (delimit (bitEncode d.1) ++ bitEncode d.2).length = _
      rw [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
      have : (bitEncode d.1).length = d.1.size := BinaryNatEncoding.length_encodeNat d.1
      omega
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, he]
    omega

/-- **The certificate is short.** On an encoding `x` of an instance `(n, E, K)`, a certificate
with at most `2 |E|` triples whose vertices are below `n` and whose stages are at most `2 |E|` has
at most `40 (|x| + 1)²` bits. -/
private theorem length_certificate_le {x : List Bool} {i : GraphColoringInstance}
    (hx : bitDecode x = some i) {c : Certificate} (hlen : c.length ≤ 2 * i.2.1.length)
    (hc : ∀ d ∈ c, d.1 < i.1 ∧ d.2.1 < 2 * i.2.1.length + 1 ∧ d.2.2 < i.1) :
    (bitEncode c).length ≤ 40 * (x.length + 1) ^ 2 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨Np, r₁, rfl, hNp, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Ep, Kp, rfl, hEp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  have en : decodeNat Np = n := Option.some.inj hNp
  have hE := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hEp
  have hsn := size_decodeNat_le Np
  rw [en] at hsn
  dsimp only at hlen hc
  have hb : ∀ d ∈ c, d.1.size ≤ Np.length + 2 * Ep.length + 2 ∧
      d.2.1.size ≤ Np.length + 2 * Ep.length + 2 ∧ d.2.2.size ≤ Np.length + 2 * Ep.length + 2 := by
    intro d hd
    obtain ⟨h₁, h₂, h₃⟩ := hc d hd
    have hs₂ : d.2.1.size ≤ d.2.1 := Nat.size_le.mpr Nat.lt_two_pow_self
    refine ⟨?_, ?_, ?_⟩
    · have := Nat.size_le_size h₁.le
      omega
    · omega
    · have := Nat.size_le_size h₃.le
      omega
  have hl := length_encode_triples_le c _ hb
  simp only [List.length_append, length_delimit]
  set X := 2 * Np.length + 1 + (2 * Ep.length + 1 + Kp.length)
  have h₁ : c.length * (10 * (Np.length + 2 * Ep.length + 2) + 5) ≤ X * (10 * (X + 1) + 5) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-! ### The check on raw bit strings -/

/-- A triple `d` of a vertex other than `w`, or with a stage below `t`, read on `delimit w ++ t`. -/
private def settledRaw (wt d : List Bool) : Bool :=
  !decide (decodeNat (firstFrame d) = decodeNat (firstFrame wt)) ||
    decide (decodeNat (firstFrame (afterFrame d)) < decodeNat (afterFrame wt))

/-- The conditions of an edge `e` for a triple `(v, t, u)`, read on
`delimit W ++ delimit u ++ delimit v ++ t`, where `W` is the certificate. -/
private def edgeCondRaw (c e : List Bool) : Bool :=
  (!(decide (decodeNat (firstFrame e) = decodeNat (firstFrame (afterFrame c))) &&
      !decide (decodeNat (afterFrame e) = decodeNat (firstFrame (afterFrame (afterFrame c))))) ||
    allF settledRaw (delimit (afterFrame e) ++ afterFrame (afterFrame (afterFrame c)))
      (firstFrame c)) &&
  (!(decide (decodeNat (afterFrame e) = decodeNat (firstFrame (afterFrame c))) &&
      !decide (decodeNat (firstFrame e) = decodeNat (firstFrame (afterFrame (afterFrame c))))) ||
    allF settledRaw (delimit (firstFrame e) ++ afterFrame (afterFrame (afterFrame c)))
      (firstFrame c))

/-- A triple `d = (v, t, u)`, read on `delimit E ++ W`, where `W` is the certificate. -/
private def entryOkRaw (c d : List Bool) : Bool :=
  anyF joinsRaw (delimit (afterFrame (afterFrame d)) ++ firstFrame d) (firstFrame c) &&
    allF settledRaw (delimit (afterFrame (afterFrame d)) ++ firstFrame (afterFrame d))
      (afterFrame c) &&
    allF edgeCondRaw (delimit (afterFrame c) ++ (delimit (afterFrame (afterFrame d)) ++
      (delimit (firstFrame d) ++ firstFrame (afterFrame d)))) (firstFrame c)

-- The canonical codes of the vertices of the triples of a raw certificate, one frame each.
private def vertCodes (w : List Bool) : List Bool :=
  (List.range (frameCount w)).flatMap fun i =>
    delimit (normalizeNat (firstFrame (frameAt (encodeNat i) w)))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (oneColorPerVertex x) (firstFrame (afterFrame x)) &&
    allF entryOkRaw (delimit (firstFrame (afterFrame x)) ++ w) w &&
    FrameCount.countCheck false (vertCodes w) [true, true] &&
    decide (decodeNat (firstFrame x) ≤ decodeNat (afterFrame (afterFrame x)) + frameCount w)

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := GraphColoringInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

-- The fields of a raw edge `(a, b)`.
private theorem edge_fields {e : List Bool} {a b : ℕ} (he : bitDecode e = some (a, b)) :
    decodeNat (firstFrame e) = a ∧ decodeNat (afterFrame e) = b := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  exact ⟨decodeNat_of_decode h₁, decodeNat_of_decode h₂⟩

-- The fields of a raw triple `(v, t, u)`.
private theorem triple_fields {d : List Bool} {v t u : ℕ} (hd : bitDecode d = some (v, t, u)) :
    decodeNat (firstFrame d) = v ∧ decodeNat (firstFrame (afterFrame d)) = t ∧
      decodeNat (afterFrame (afterFrame d)) = u := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hd
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  exact ⟨decodeNat_of_decode h₁, decodeNat_of_decode h₃, decodeNat_of_decode h₄⟩

private theorem settledRaw_eq (wp tp : List Bool) {w : List Bool} {c : Certificate}
    (hw : bitDecode w = some c) :
    allF settledRaw (delimit wp ++ tp) w = settled c (decodeNat wp) (decodeNat tp) := by
  rw [settled, allF_decode hw]
  intro d dd hd
  obtain ⟨dv, dt, du⟩ := dd
  obtain ⟨h₁, h₂, -⟩ := triple_fields hd
  simp only [settledRaw, firstFrame_delimit, afterFrame_delimit, h₁, h₂]

private theorem edgeCondRaw_eq (wr up vp tp : List Bool) {Ew : List Bool} {E : List (ℕ × ℕ)}
    {c : Certificate} (hE : bitDecode Ew = some E) (hw : bitDecode wr = some c) :
    allF edgeCondRaw (delimit wr ++ (delimit up ++ (delimit vp ++ tp))) Ew =
      E.all (edgeCond c (decodeNat vp) (decodeNat tp) (decodeNat up)) := by
  rw [allF_decode hE]
  intro e f hf
  obtain ⟨f₁, f₂⟩ := f
  obtain ⟨h₁, h₂⟩ := edge_fields hf
  simp only [edgeCondRaw, edgeCond, firstFrame_delimit, afterFrame_delimit,
    settledRaw_eq _ _ hw, h₁, h₂]

private theorem entryOkRaw_eq (Ew : List Bool) {w d : List Bool} {E : List (ℕ × ℕ)}
    {c : Certificate} {dd : ℕ × ℕ × ℕ} (hE : bitDecode Ew = some E) (hw : bitDecode w = some c)
    (hd : bitDecode d = some dd) : entryOkRaw (delimit Ew ++ w) d = entryOk E c dd := by
  obtain ⟨v, t, u⟩ := dd
  obtain ⟨h₁, h₂, h₃⟩ := triple_fields hd
  simp only [entryOkRaw, entryOk, edgeIn, firstFrame_delimit, afterFrame_delimit,
    GraphColoring.EdgeListCheck.anyF_joinsRaw hE, settledRaw_eq _ _ hw,
    edgeCondRaw_eq _ _ _ _ hE hw, h₁, h₂, h₃]

-- A decoded list is the concatenation of the frames of raw payloads, one per element.
private theorem vertCodes_eq {w : List Bool} {c : Certificate} (hw : bitDecode w = some c) :
    vertCodes w = bitEncode (c.map Prod.fst) := by
  refine (flatMapFrames_eq hw (c := [])
    (F := fun _ p => delimit (normalizeNat (firstFrame p)))
    (G := fun d => delimit (encodeNat d.1)) fun p d hd => ?_).trans ?_
  · rw [normalizeNat_eq_encode_decode, (triple_fields hd).1]
  · clear hw
    induction c with
    | nil => rfl
    | cons d c ih => exact congrArg (delimit (encodeNat d.1) ++ ·) ih

private theorem frameCount_eq {w : List Bool} {c : Certificate} (hw : bitDecode w = some c) :
    frameCount w = c.length := by
  simpa [List.length_flatMap] using congrArg List.length
    (flatMapFrames_eq hw (c := []) (F := fun _ _ => [false]) (G := fun _ => [false])
      fun _ _ _ => rfl)

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : GraphColoringInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hN, hEK⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hEK
  have en := decodeNat_of_decode hN
  have eK := decodeNat_of_decode hK
  have hgc : GraphColoring.Verification.gcCheck (oneColorPerVertex x) (firstFrame (afterFrame x)) =
      GraphColoring.Verification.ok n n E E := by
    simp [GraphColoring.Verification.gcCheck,
      GraphColoring.EdgeListCheck.bitDecode_oneColorPerVertex hx, hE]
  have hent : allF entryOkRaw (delimit (firstFrame (afterFrame x)) ++ w) w = c.all (entryOk E c) :=
    allF_decode hw fun d dd hd => entryOkRaw_eq _ hE hw hd
  simp only [checkRaw, check, hgc, hent, vertCodes_eq hw, FrameRows.countCheck_bitEncode,
    frameCount_eq hw, en, eK]

private theorem verify_of_decode {x w : List Bool} {i : GraphColoringInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := GraphColoringInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hNat (a b : List Bool → List Bool) (ha : IsPolyTime a) (hb : IsPolyTime b) :=
    polyNatEq ha hb
  have hSettled : IsPolyTime fun s => settledRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (hNat _ _ (hA.comp hF) (hF.comp hF)))
      (polyNatLt ((hA.comp hA).comp hF) (hF.comp hA))
  -- The fields of the context `delimit W ++ delimit u ++ delimit v ++ t` of an edge condition.
  have hW' : IsPolyTime fun s => firstFrame (firstFrame s) := hF.comp hF
  have hu' : IsPolyTime fun s => firstFrame (afterFrame (firstFrame s)) := (hF.comp hA).comp hF
  have hv' : IsPolyTime fun s => firstFrame (afterFrame (afterFrame (firstFrame s))) :=
    ((hF.comp hA).comp hA).comp hF
  have ht' : IsPolyTime fun s => afterFrame (afterFrame (afterFrame (firstFrame s))) :=
    ((hF.comp hA).comp hA).comp hA
  have he₁ : IsPolyTime fun s => firstFrame (afterFrame s) := hA.comp hF
  have he₂ : IsPolyTime fun s => afterFrame (afterFrame s) := hA.comp hA
  have hEdgeCond : IsPolyTime fun s => edgeCondRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (combine Bool.or (polyNotB (combine Bool.and (hNat _ _ he₁ hu')
        (polyNotB (hNat _ _ he₂ hv')))) (polyAllF hSettled (polyPack he₂ ht') hW'))
      (combine Bool.or (polyNotB (combine Bool.and (hNat _ _ he₂ hu')
        (polyNotB (hNat _ _ he₁ hv')))) (polyAllF hSettled (polyPack he₁ ht') hW'))
  -- The fields of a triple `d = (v, t, u)` and of the context `delimit E ++ W`.
  have hE' : IsPolyTime fun s => firstFrame (firstFrame s) := hF.comp hF
  have hWc : IsPolyTime fun s => afterFrame (firstFrame s) := hF.comp hA
  have hv : IsPolyTime fun s => firstFrame (afterFrame s) := hA.comp hF
  have ht : IsPolyTime fun s => firstFrame (afterFrame (afterFrame s)) := (hA.comp hA).comp hF
  have hu : IsPolyTime fun s => afterFrame (afterFrame (afterFrame s)) := (hA.comp hA).comp hA
  have hEntry : IsPolyTime fun s => entryOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyAnyF
      GraphColoring.EdgeListCheck.isPolyTime_joinsRaw (polyPack hu hv) hE')
      (polyAllF hSettled (polyPack hu ht) hWc))
      (polyAllF hEdgeCond (polyPack hWc (polyPack hu (polyPack hv ht))) hE')
  have hN := hX.comp hF
  have hEx := (hX.comp hA).comp hF
  have hKx := (hX.comp hA).comp hA
  have hgc : IsPolyTime fun s =>
      GraphColoring.Verification.gcCheck (oneColorPerVertex (X s))
        (firstFrame (afterFrame (X s))) :=
    (polyPair (hX.comp GraphColoring.EdgeListCheck.isPolyTime_oneColorPerVertex) hEx).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have hent := polyAllF hEntry (polyPack hEx hW) hW
  have hconst := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have hcodes : IsPolyTime fun s => vertCodes (W s) :=
    polyFlatMapFrames (F := fun _ p => delimit (normalizeNat (firstFrame p))) (hconst []) hW
      (((hA.comp hF).comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp
        polyDelimit)
  have hdist : IsPolyTime fun s => FrameCount.countCheck false (vertCodes (W s)) [true, true] :=
    (polyPair hcodes (hconst [true, true])).comp (FrameCount.isPolyTime_countCheck false)
  have hNum {f : List Bool → List Bool} (hf : IsPolyTime f) : IsPolyTime fun s => decodeNat (f s) :=
    hf.comp MetaMathlibExt.ComplexityTheory.PolyTime.bitsNat
  have hlen : IsPolyTime fun s => frameCount (W s) := by
    simpa [Function.comp_def] using (hW.comp Cslib.Complexity.PolyTimeKit.polyUnaryFrameCount).comp
      MetaMathlibExt.ComplexityTheory.PolyTime.length
  have hcnt := Cslib.Complexity.PolyTimeKit.polyLeNat (hNum hN)
    (Cslib.Complexity.PolyTimeKit.polyAddNat (hNum hKx) hlen)
  exact combine Bool.and (combine Bool.and (combine Bool.and hgc hent) hdist) hcnt

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable GraphColoringInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### Membership in NP -/

/-- **ZERO FORCING NUMBER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem zeroForcingNumber_mem_NP :
    zeroForcingNumberDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := GraphColoringInstance) x with
  | none =>
    simp [zeroForcingNumberDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [zeroForcingNumberDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen, hb⟩ := check_complete hw hf
      refine ⟨bitEncode c, ?_, ?_⟩
      · simpa using length_certificate_le hx hlen hb
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.ZeroForcingNumber
