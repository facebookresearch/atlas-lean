/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwoDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to PARTITION INTO PERFECT MATCHINGS with K = 2

After `Karp.reduceCol`, represent each vertex by a four-clique. It must split two against two,
so the partner of its first vertex encodes one of three colors. Edges between cliques must
cross the split. Wiring every first vertex to a common reference makes all first vertices agree.
For each input edge and color, wire one such first vertex and the two positions for that color
to three positions in a fresh clique. A split exists exactly when the three bits are not all
equal, so the endpoints cannot both have that color.

The counter conversion uses `PolynomialEncoding.UnaryNat.run_raw` with `Host.isPolyTime_reduction`;
compare the framed conversion in `CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwo

open PartitionIntoPerfectMatchings (Graph PartitionIntoPerfectMatchingsFeasible
  PartitionIntoPerfectMatchingsInstance)
open Cslib.Complexity.Karp BitstringEncoding

private abbrev Edges := List (ℕ × ℕ)

-- Every pair is stored in increasing order.
private def Good (n : ℕ) (es : Edges) :=
  es.Nodup ∧ ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n

private def Link (es : Edges) (x y : ℕ) := (x, y) ∈ es ∨ (y, x) ∈ es

private def Fits (n : ℕ) (es : Edges) (f : ℕ → Bool) :=
  ∀ x < n, ∃! y, Link es x y ∧ f y = f x

private theorem Good.ends {n : ℕ} {es : Edges} (h : Good n es) {x y : ℕ} (he : Link es x y) :
    x < n ∧ y < n ∧ x ≠ y := by
  rcases he with he | he <;> have := h.2 _ he <;> dsimp only at this <;> omega

private theorem feasible_iff {n : ℕ} {es : Edges} (h : Good n es) :
    PartitionIntoPerfectMatchingsFeasible (n, es, 2) ↔ ∃ f, Fits n es f := by
  have adj (x y : Fin n) : (Graph (n, es, 2)).Adj x y ↔ Link es x y := by
    rw [Graph, edgeGraph, SimpleGraph.fromRel_adj]
    exact ⟨And.right, fun he => ⟨fun eq => (h.ends he).2.2 (congrArg Fin.val eq), he⟩⟩
  constructor
  · rintro ⟨k, hk, c, hc⟩
    change k ≤ 2 at hk
    let f (x : ℕ) := if hx : x < n then decide ((c ⟨x, hx⟩).val = 0) else false
    have eq (x y : Fin n) : f x = f y ↔ c x = c y := by
      simp only [f, dite_eq_left x.isLt, dite_eq_left y.isLt, Fin.eta, decide_eq_decide,
        Fin.ext_iff]
      omega
    refine ⟨f, fun x hx => ?_⟩
    let u : Fin n := ⟨x, hx⟩
    obtain ⟨v, hv, hu⟩ := hc (c u) (v := u) rfl
    simp only [SimpleGraph.Subgraph.induce_adj, SimpleGraph.Subgraph.top_adj, Set.mem_ofPred_eq,
      adj, true_and] at hv hu
    refine ⟨v, ⟨hv.2, (eq v u).2 hv.1⟩, ?_⟩
    rintro y ⟨he, hy⟩
    let w : Fin n := ⟨y, (h.ends he).2.1⟩
    exact congrArg Fin.val (hu w ⟨(eq w u).1 hy, he⟩)
  · rintro ⟨f, hf⟩
    let b : Bool → Fin 2 := fun v => if v then 1 else 0
    have inj : Function.Injective b := by intro x y; cases x <;> cases y <;> decide
    refine ⟨2, le_rfl, fun v => b (f v), fun j v hv => ?_⟩
    change b (f v) = j at hv
    subst j
    obtain ⟨y, ⟨he, hy⟩, hu⟩ := hf v v.isLt
    simp only [SimpleGraph.Subgraph.induce_adj, SimpleGraph.Subgraph.top_adj, Set.mem_ofPred_eq,
      adj, true_and, inj.eq_iff]
    exact ⟨⟨y, (h.ends he).2.1⟩, ⟨hy, he⟩, fun w hw => Fin.ext (hu w ⟨hw.2, hw.1⟩)⟩

private def tile (n : ℕ) : Edges :=
  [(n, n + 1), (n, n + 2), (n, n + 3), (n + 1, n + 2), (n + 1, n + 3), (n + 2, n + 3)]

private def Wires (n : ℕ) (ws : Edges) :=
  ws.Nodup ∧ ∀ e ∈ ws, e.1 < n ∧ n ≤ e.2 ∧ e.2 < n + 4

private theorem Good.add {n : ℕ} {es ws : Edges} (h : Good n es) (hw : Wires n ws) :
    Good (n + 4) (es ++ (tile n ++ ws)) := by
  have ht : ∀ e ∈ tile n, n ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < n + 4 := by
    simp [tile]
  refine ⟨List.nodup_append.mpr ⟨h.1, List.nodup_append.mpr ⟨by simp [tile], hw.1, ?_⟩, ?_⟩, ?_⟩
  · rintro e he _ h' rfl
    exact (hw.2 e h').1.not_ge (ht e he).1
  · rintro e he _ h' rfl
    have := h.2 e he
    rcases List.mem_append.mp h' with h' | h'
    · have := ht e h'; omega
    · have := hw.2 e h'; omega
  · intro e he
    simp only [List.mem_append] at he
    rcases he with he | he | he
    · have := h.2 e he; omega
    · exact (ht e he).2
    · have := hw.2 e he; omega

private def Pick (g : Fin 4 → Bool) := ∃ i : Fin 3, ∀ j : Fin 3, g j.succ = g 0 ↔ j = i

-- With two colors, at most one partner per vertex in a four-clique already forces a pairing.
private theorem four (g : Fin 4 → Bool) :
    ((∀ i j k, i ≠ j → i ≠ k → g j = g i → g k = g i → j = k) → Pick g) ∧
    (Pick g → ∀ i, ∃ j, i ≠ j ∧ g j = g i ∧ ∀ k, i ≠ k → g k = g i → k = j) := by
  have eq : g = ![g 0, g 1, g 2, g 3] := by funext i; fin_cases i <;> rfl
  rw [eq]
  generalize g 0 = a, g 1 = b, g 2 = c, g 3 = d
  unfold Pick
  constructor <;> revert a b c d <;> decide

private def row (f : ℕ → Bool) (n : ℕ) (i : Fin 4) := f (n + i.val)

private theorem fits_add {n : ℕ} {es ws : Edges} (h : Good n es) (hw : Wires n ws)
    (f : ℕ → Bool) : Fits (n + 4) (es ++ (tile n ++ ws)) f ↔
      Fits n es f ∧ Pick (row f n) ∧ ∀ e ∈ ws, f e.1 ≠ f e.2 := by
  let all := es ++ (tile n ++ ws)
  have decomp (x y : ℕ) : Link all x y ↔ Link es x y ∨ Link (tile n) x y ∨ Link ws x y := by
    simp only [all, Link, List.mem_append]
    tauto
  have clique (x y : ℕ) : Link (tile n) x y ↔
      n ≤ x ∧ x < n + 4 ∧ n ≤ y ∧ y < n + 4 ∧ x ≠ y := by
    simp only [tile, Link, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    omega
  have inside (i j : Fin 4) (hne : i ≠ j) : Link all (n + i.val) (n + j.val) :=
    (decomp ..).2 (.inr (.inl ((clique ..).2 (by omega))))
  have restrict (cross : ∀ e ∈ ws, f e.1 ≠ f e.2) (x y : ℕ) (hy : f y = f x) :
      Link all x y ↔ Link es x y ∨ Link (tile n) x y := by
    rw [decomp]
    have hn : ¬ Link ws x y := by
      rintro (he | he)
      · exact cross _ he hy.symm
      · exact cross _ he hy
    simp [hn]
  have old (cross : ∀ e ∈ ws, f e.1 ≠ f e.2) (x : ℕ) (hx : x < n) :
      (∃! y, Link all x y ∧ f y = f x) = (∃! y, Link es x y ∧ f y = f x) := by
    apply congrArg ExistsUnique
    funext y
    have hn : ¬ Link (tile n) x y := fun he => hx.not_ge ((clique ..).1 he).1
    exact propext (and_congr_left fun hy => by rw [restrict cross x y hy, or_iff_left hn])
  constructor
  · intro hf
    have uniq (x y z : ℕ) (hx : x < n + 4) (hy : Link all x y) (hz : Link all x z)
        (ey : f y = f x) (ez : f z = f x) : y = z := (hf x hx).unique ⟨hy, ey⟩ ⟨hz, ez⟩
    have hp : Pick (row f n) := (four _).1 fun i j k hij hik ej ek => Fin.ext
      (Nat.add_left_cancel (uniq _ _ _ (by omega) (inside i j hij) (inside i k hik) ej ek))
    have cross : ∀ e ∈ ws, f e.1 ≠ f e.2 := by
      intro e he heq
      obtain ⟨ha, hb, hc⟩ := hw.2 e he
      let i : Fin 4 := ⟨e.2 - n, by omega⟩
      have hi : n + i.val = e.2 := by dsimp [i]; omega
      obtain ⟨j, hij, hj, -⟩ := (four _).2 hp i
      have hw' : Link all (n + i.val) e.1 := by rw [hi]; exact (decomp ..).2 (.inr (.inr (.inr he)))
      have := uniq _ _ _ (by omega) hw' (inside i j hij) (hi.symm ▸ heq) hj
      omega
    exact ⟨fun x hx => (old cross x hx).mp (hf x (by omega)), hp, cross⟩
  · rintro ⟨hf, hp, cross⟩ x hx
    by_cases ho : x < n
    · exact (old cross x ho).mpr (hf x ho)
    let i : Fin 4 := ⟨x - n, by omega⟩
    have hi : x = n + i.val := by dsimp [i]; omega
    obtain ⟨j, hij, hj, hu⟩ := (four _).2 hp i
    refine ⟨n + j.val, by rw [hi]; exact ⟨inside _ _ hij, hj⟩, ?_⟩
    rintro y ⟨he, hy⟩
    have ht := ((restrict cross x y hy).1 he).resolve_left fun he => ho (h.ends he).1
    have := (clique ..).1 ht
    let k : Fin 4 := ⟨y - n, by omega⟩
    have hk : y = n + k.val := by dsimp [k]; omega
    rw [hk, hi] at hy
    rw [hk, hu k (by omega) hy]

-- Tile zero is a reference. Each vertex tile has its first position wired to zero.
private def base (v : ℕ) := 4 * v + 4

private def vertex (m : ℕ) := tile m ++ [(0, m)]

private def vertices : ℕ → Edges
  | 0 => tile 0
  | v + 1 => vertices v ++ vertex (base v)

private theorem vertices_good (n : ℕ) : Good (base n) (vertices n) := by
  induction n with
  | zero => unfold Good; simp [vertices, tile, base]
  | succ n ih =>
    rw [vertices, show base (n + 1) = base n + 4 by unfold base; omega]
    exact ih.add (by simp [Wires, base])

private theorem vertices_fit (n : ℕ) (f : ℕ → Bool) :
    Fits (base n) (vertices n) f ↔ Pick (row f 0) ∧
      ∀ v < n, Pick (row f (base v)) ∧ f 0 ≠ f (base v) := by
  induction n with
  | zero =>
    have h := fits_add (n := 0) (es := []) (ws := []) (by simp [Good]) (by simp [Wires]) f
    simpa [vertices, base, show Fits 0 [] f by simp [Fits]] using h
  | succ n ih =>
    rw [vertices, vertex, show base (n + 1) = base n + 4 by unfold base; omega,
      fits_add (vertices_good n) (by simp [Wires, base]), ih, Nat.forall_lt_succ_right]
    simp [and_assoc]

-- Three wires on a tile test that the three old bits are not all equal.
private abbrev Test := ℕ × ℕ × ℕ

private def pins (m : ℕ) (t : Test) : Edges := [(t.1, m), (t.2.1, m + 1), (t.2.2, m + 2)]

private def Below (m : ℕ) (t : Test) := t.1 < m ∧ t.2.1 < m ∧ t.2.2 < m

private def Pass (f : ℕ → Bool) (t : Test) := ¬(f t.2.1 = f t.1 ∧ f t.2.2 = f t.1)

private def tests (m : ℕ) : List Test → Edges
  | [] => []
  | t :: ts => (tile m ++ pins m t) ++ tests (m + 4) ts

private theorem tests_spec {m : ℕ} {es : Edges} (h : Good m es) (ts : List Test)
    (hb : ∀ t ∈ ts, Below m t) :
    Good (m + 4 * ts.length) (es ++ tests m ts) ∧
      ((∃ f, Fits (m + 4 * ts.length) (es ++ tests m ts) f) ↔
        ∃ f, Fits m es f ∧ ∀ t ∈ ts, Pass f t) := by
  induction ts generalizing m es with
  | nil => simp [tests, h]
  | cons t ts ih =>
    have ht := hb t (by simp)
    have hw : Wires m (pins m t) := by
      simp [pins, Wires]; unfold Below at ht; omega
    have rest : ∀ u ∈ ts, Below m u := fun u hu => hb u (List.mem_cons_of_mem _ hu)
    have next : ∀ u ∈ ts, Below (m + 4) u := by
      intro u hu; have := rest u hu; unfold Below at *; omega
    rw [tests, ← List.append_assoc, List.length_cons,
      show m + 4 * (ts.length + 1) = m + 4 + 4 * ts.length by omega]
    obtain ⟨hg, hi⟩ := ih (h.add hw) next
    refine ⟨hg, hi.trans ?_⟩
    constructor
    · rintro ⟨f, hf, hr⟩
      obtain ⟨ho, hp, hc⟩ := (fits_add h hw f).mp hf
      simp only [pins, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_true] at hc
      refine ⟨f, ho, List.forall_mem_cons.mpr ⟨?_, hr⟩⟩
      obtain ⟨i, hi⟩ := hp
      have q := hi 0
      have r := hi 1
      change f (m + 1) = f m ↔ (0 : Fin 3) = i at q
      change f (m + 2) = f m ↔ (1 : Fin 3) = i at r
      rintro ⟨hb, hc'⟩
      rw [hb, hc'] at hc
      have h := Bool.eq_not_of_ne hc.1.symm
      have h0 := q.mp ((Bool.eq_not_of_ne hc.2.1.symm).trans h.symm)
      have h1 := r.mp ((Bool.eq_not_of_ne hc.2.2.symm).trans h.symm)
      exact absurd (h0.trans h1.symm) (by decide)
    · rintro ⟨f, hf, hr⟩
      obtain ⟨ok, tail⟩ := List.forall_mem_cons.mp hr
      have fill : ∀ a b c : Bool, ¬(b = a ∧ c = a) → ∃ d, Pick ![!a, !b, !c, d] := by
        unfold Pick; decide
      obtain ⟨d, hd⟩ := fill _ _ _ ok
      let g := ![!f t.1, !f t.2.1, !f t.2.2, d]
      let F (x : ℕ) := if x < m then f x else g ⟨(x - m) % 4, by omega⟩
      have old (x : ℕ) (hx : x < m) : F x = f x := by simp [F, hx]
      have new : row F m = g := by funext i; fin_cases i <;> simp [row, F]
      refine ⟨F, (fits_add h hw F).2 ⟨?_, new ▸ hd, ?_⟩, ?_⟩
      · intro x hx
        have eq : (fun y => Link es x y ∧ F y = F x) = (fun y => Link es x y ∧ f y = f x) := by
          funext y
          exact propext (and_congr_right fun hy => by rw [old x hx, old y (h.ends hy).2.1])
        exact (congrArg ExistsUnique eq).mpr (hf x hx)
      · obtain ⟨ha, hb, hc⟩ := ht
        simp [pins, F, g, ha, hb, hc]
      · intro u hu
        obtain ⟨ha, hb, hc⟩ := rest u hu
        simpa only [Pass, old _ ha, old _ hb, old _ hc] using (show Pass f u from tail u hu)

private def checkColor (e : ℕ × ℕ) (i : Fin 3) : Test :=
  (base e.1, base e.1 + i.succ.val, base e.2 + i.succ.val)

private def checks (es : Edges) := es.flatMap fun e => (List.finRange 3).map (checkColor e)

private theorem checks_length (es : Edges) : (checks es).length = 3 * es.length := by
  simp [checks, Nat.mul_comm]

private theorem check_pass (n : ℕ) (es : Edges) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (f : ℕ → Bool) (c : ℕ → Fin 3)
    (ha : ∀ v < n, f 0 ≠ f (base v))
    (hc : ∀ v < n, ∀ i : Fin 3, f (base v + i.succ.val) = f (base v) ↔ i = c v) :
    (∀ t ∈ checks es, Pass f t) ↔ ColProper c es := by
  have iff (e) (he : e ∈ es) (i) : Pass f (checkColor e i) ↔ ¬(i = c e.1 ∧ i = c e.2) := by
    obtain ⟨hu, hv⟩ := hb e he
    have eq := (Bool.eq_not_of_ne (ha _ hu).symm).trans (Bool.eq_not_of_ne (ha _ hv).symm).symm
    unfold Pass checkColor
    dsimp only
    rw [hc _ hu, eq, hc _ hv]
  constructor
  · intro h e he hEq
    exact (iff e he (c e.1)).1 (h _ (List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr
      ⟨_, List.mem_finRange _, rfl⟩⟩)) ⟨rfl, hEq⟩
  · intro h t ht
    obtain ⟨e, he, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
    exact (iff e he i).2 fun h' => h e he (h'.1.symm.trans h'.2)

private def target (n : ℕ) (es : Edges) : PartitionIntoPerfectMatchingsInstance :=
  (base n + 12 * es.length, vertices n ++ tests (base n) (checks es), 2)

private theorem target_spec (n : ℕ) (es : Edges) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    Good (target n es).1 (target n es).2.1 ∧
      (PartitionIntoPerfectMatchingsFeasible (target n es) ↔ ∃ c, ColProper c es) := by
  have bounds : ∀ t ∈ checks es, Below (base n) t := by
    intro t ht
    obtain ⟨e, he, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
    have := hb e he
    simp only [Below, checkColor, base, Fin.val_succ]; omega
  have spec := tests_spec (vertices_good n) (checks es) bounds
  rw [checks_length, ← Nat.mul_assoc] at spec
  refine ⟨spec.1, (feasible_iff spec.1).trans (spec.2.trans ?_)⟩
  constructor
  · rintro ⟨f, hf, hp⟩
    have hv := ((vertices_fit n f).1 hf).2
    have pick (v : ℕ) : ∃ i : Fin 3, v < n → ∀ j : Fin 3,
        f (base v + j.succ.val) = f (base v) ↔ j = i := by
      by_cases h : v < n
      · obtain ⟨i, hi⟩ := (hv v h).1
        exact ⟨i, fun _ => hi⟩
      · exact ⟨0, fun h' => (h h').elim⟩
    choose c hc using pick
    exact ⟨c, (check_pass n es hb f c (fun v h => (hv v h).2) hc).1 hp⟩
  · rintro ⟨c, hc⟩
    let f (x : ℕ) := if x < 4 then decide (2 ≤ x) else
      decide (x % 4 = 0 ∨ x % 4 = (c (x / 4 - 1)).val + 1)
    have a (v : ℕ) : f (base v) = true := by
      have hl : ¬base v < 4 := by unfold base; omega
      simp only [f, ite_eq_right hl, decide_eq_true_eq]
      left; unfold base; omega
    have b (v : ℕ) (i : Fin 3) : f (base v + i.succ.val) = f (base v) ↔ i = c v := by
      rw [a]
      have hl : ¬base v + i.succ.val < 4 := by unfold base; omega
      have hv : (base v + i.succ.val) / 4 - 1 = v := by unfold base; omega
      have hm : (base v + i.succ.val) % 4 = i.val + 1 := by
        simp only [base, Fin.val_succ]; omega
      simp only [f, ite_eq_right hl, hv, hm, decide_eq_true_eq, Fin.ext_iff]
      omega
    have ha (v : ℕ) : f 0 ≠ f (base v) := by rw [a]; simp [f]
    refine ⟨f, (vertices_fit n f).2 ⟨?_, fun v _ => ⟨⟨c v, b v⟩, ha v⟩⟩,
      (check_pass n es hb f c (fun v _ => ha v) (fun v _ => b v)).2 hc⟩
    refine ⟨0, fun i => ?_⟩
    fin_cases i <;> simp [row, f]

/-! ### Emitting the graph in polynomial time -/

open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open StreamScan FrameLoop ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyEncode polyDecode polySize)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

-- Only unary counters are expanded. Binary output uses the library's unary-to-binary machine.
private def Count (n : Bits → ℕ) := IsPolyTime (fun x => List.replicate (n x) false)

private theorem countLength {f : Bits → Bits} (h : IsPolyTime f) :
    Count (fun x => (f x).length) := by
  simpa [Count, Function.comp_def] using h.comp (polySize Polynomial.X)

private theorem Count.plus {n : Bits → ℕ} (h : Count n) (k : ℕ) : Count (fun x => n x + k) := by
  simpa [Count, List.replicate_append_replicate] using
    polyAppend h (polyConst (List.replicate k false))

private theorem Count.base {n : Bits → ℕ} (h : Count n) : Count (fun x => base (n x)) := by
  have hp := IsPolyTime.comp h (polySize (Polynomial.C 4 * Polynomial.X + Polynomial.C 4))
  simp only [Function.comp_def, List.length_replicate, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X] at hp
  exact hp

private theorem Count.binary {n : Bits → ℕ} (h : Count n) :
    IsPolyTime (fun x => bitEncode (n x)) := by
  have conv : IsPolyTime (fun x : Bits => bitEncode x.length) := by
    apply Host.isPolyTime_reduction (c := UnaryNat.component false) (cX := EmitSS.K.A)
      (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done)
      (Equiv.refl Bool) _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
    intro x
    let S := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
      (x.map fun _ => EmitSS.U)
    obtain ⟨v, T, hr, ho, -⟩ := UnaryNat.run_raw x.length [] false S (by simp [S, TM2Program.cnt])
      (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
    exact ⟨v, T, by simpa [UnaryNat.component, S] using hr,
      by change T .O = List.map id _; simpa using ho⟩
  simpa [Function.comp_def] using IsPolyTime.comp h conv

private def Emits (g : Bits → Edges) := IsPolyTime (fun s => bitEncode (g s))

private theorem Emits.cons {u v : Bits → ℕ} {g : Bits → Edges} (hu : Count u) (hv : Count v)
    (hg : Emits g) : Emits (fun s => (u s, v s) :: g s) :=
  polyPack (polyPack hu.binary hv.binary) hg

private theorem Emits.append {f g : Bits → Edges} (hf : Emits f) (hg : Emits g) :
    Emits (fun s => f s ++ g s) := by
  simpa only [Emits, bitEncode_eq_flatMap, List.flatMap_append] using polyAppend hf hg

private theorem emitTile {m : Bits → ℕ} (h : Count m) : Emits (fun s => tile (m s)) := by
  have e : Emits (fun _ => []) := polyConst []
  exact Emits.cons h (h.plus 1) (Emits.cons h (h.plus 2) (Emits.cons h (h.plus 3)
    (Emits.cons (h.plus 1) (h.plus 2) (Emits.cons (h.plus 1) (h.plus 3)
      (Emits.cons (h.plus 2) (h.plus 3) e)))))

private def batch (m u v : ℕ) := tests m (checks [(u, v)])

private theorem emitBatch {m u v : Bits → ℕ} (hm : Count m) (hu : Count u) (hv : Count v) :
    Emits (fun s => batch (m s) (u s) (v s)) := by
  have clip {p : Bits → ℕ} (hp : Count p) (i : Fin 3) :
      Emits (fun s => tile (p s) ++ pins (p s) (checkColor (u s, v s) i)) := by
    have e : Emits (fun _ => []) := polyConst []
    exact (emitTile hp).append (Emits.cons hu.base hp
      (Emits.cons (hu.base.plus i.succ.val) (hp.plus 1)
        (Emits.cons (hv.base.plus i.succ.val) (hp.plus 2) e)))
  exact (clip hm 0).append ((clip (hm.plus 4) 1).append
    ((clip ((hm.plus 4).plus 4) 2).append (show Emits (fun _ => []) from polyConst [])))

-- The input consists of unary numbers terminated by zero. Frame each number separately.
private def frameInput := scan (fun (_ : Unit) b => ((), if b then [true, false] else [false]))
  (fun _ => []) ()

private def pending : Edges → Bits
  | [] => []
  | (u, v) :: es =>
    delimit (List.replicate u false) ++ (delimit (List.replicate v false) ++ pending es)

private theorem framed (n : ℕ) (es : Edges) :
    frameInput (encodeE n es) = delimit (List.replicate n false) ++ pending es := by
  have split (k : ℕ) (r : Bits) : frameInput (List.replicate k true ++ false :: r) =
      delimit (List.replicate k false) ++ frameInput r := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, delimit, frameInput, scan] at ih ⊢
      rw [ih]; rfl
  unfold encodeE
  rw [split]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
      split, ih, pending]

-- A state records the next free index, the remaining vertices, the remaining edges and
-- the encoded output edge list so far. One step handles a vertex or an entire edge.
private def pack (m : ℕ) (r xs out : Bits) : Bits :=
  delimit (List.replicate m false) ++ (delimit r ++ (delimit xs ++ out))

private def init (x : Bits) := pack 4 (firstFrame (frameInput x)) (afterFrame (frameInput x))
  (bitEncode (tile 0))

private def step (s : Bits) : Bits :=
  let m := (firstFrame s).length
  let r := firstFrame (afterFrame s)
  let xs := firstFrame (afterFrame (afterFrame s))
  let out := afterFrame (afterFrame (afterFrame s))
  if r.isEmpty then
    if xs.isEmpty then s else
      pack (m + 12) [] (afterFrame (afterFrame xs))
        (out ++ bitEncode (batch m (firstFrame xs).length (firstFrame (afterFrame xs)).length))
  else pack (m + 4) r.tail xs (out ++ bitEncode (vertex m))

private def finish (s : Bits) := delimit (bitEncode (firstFrame s).length) ++
  (delimit (afterFrame (afterFrame (afterFrame s))) ++ bitEncode (2 : ℕ))

private theorem polyStep : IsPolyTime step := by
  have m := countLength polyFirstFrame
  have r := polyAfterFrame.comp polyFirstFrame
  have xs := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have out := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have zero : Count (fun _ => 0) := polyConst []
  have vert := (emitTile m).append (Emits.cons zero m (show Emits (fun _ => []) from polyConst []))
  have edges := emitBatch m (countLength (xs.comp polyFirstFrame))
    (countLength ((xs.comp polyAfterFrame).comp polyFirstFrame))
  exact polyIte (r.comp polyIsEmpty) (polyIte (xs.comp polyIsEmpty) (polyDecode polyEncode)
    (polyPack (m.plus 12) (polyPack (polyConst []) (polyPack ((xs.comp polyAfterFrame).comp
      polyAfterFrame) (polyAppend out edges)))))
    (polyPack (m.plus 4) (polyPack (r.comp polyTail) (polyPack xs (polyAppend out vert))))

-- Keep the state in a fixed-size buffer to apply bounded iteration. Zipping with zeros
-- truncates a word to the shorter length; the capacity proof below excludes data loss.
private def buffer (b : ℕ) (s : Bits) := (delimit s ++ List.replicate b false).take b

private theorem buffer_length (b : ℕ) (s : Bits) : (buffer b s).length = b := by
  simp [buffer]

private theorem read_buffer {b : ℕ} {s : Bits} (h : 2 * s.length + 1 ≤ b) :
    firstFrame (buffer b s) = s := by
  have he : (delimit s).length ≤ b := by rw [length_delimit]; omega
  rw [buffer, List.take_append, List.take_of_length_le he, firstFrame_delimit]

private theorem polyBuffer {n : Bits → ℕ} {f : Bits → Bits} (hn : Count n) (hf : IsPolyTime f) :
    IsPolyTime (fun s => buffer (n s) (f s)) := by
  have clip (x : Bits) (b : ℕ) : List.zipWith xor x (List.replicate b false) = x.take b := by
    induction x generalizing b with
    | nil => simp
    | cons a x ih => cases b <;> simp [List.replicate_succ, ih]
  simpa only [Function.comp_def, clip, buffer] using
    (polyPair (polyPack hf hn) hn).comp ZipXor.isPolyTime_zipWith_xor

private def advance (x : Bits) := buffer x.length (step (firstFrame x))

private def run (b k : ℕ) (s : Bits) := firstFrame (advance^[k] (buffer b s))

private theorem run_succ {b : ℕ} {s : Bits} (h : 2 * s.length + 1 ≤ b) (k : ℕ) :
    run b (k + 1) s = run b k (step s) := by
  have hs : advance (buffer b s) = buffer b (step s) := by
    rw [advance, buffer_length, read_buffer h]
  rw [run, Function.iterate_succ_apply, hs, run]

private def capacity (x : Bits) := 5000 * (x.length + 1) ^ 2

private def convertGraph (x : Bits) := finish (run (capacity x) (3 * capacity x + 1) (init x))

private theorem polyConvert : IsPolyTime convertGraph := by
  have hi : IsPolyTime (fun x : Bits => x) := polyDecode polyEncode
  have ha : IsPolyTime advance := polyBuffer (countLength hi) (polyFirstFrame.comp polyStep)
  have loop := ha.iterate 0 (by
    intro x; simp only [length_bitEncode_bits, advance, buffer_length, Nat.add_zero, le_refl])
  have hp : Count capacity := by
    have hp := polySize (Polynomial.C 5000 * (Polynomial.X + Polynomial.C 1) ^ 2)
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at hp
    exact hp
  have hf : IsPolyTime frameInput := polyScan _ _ _
  have start : IsPolyTime init := polyPack (polyConst _) (polyPack (hf.comp polyFirstFrame)
    (polyPack (hf.comp polyAfterFrame) (polyConst _)))
  have done : IsPolyTime finish := polyPack (countLength polyFirstFrame).binary
    (polyPack ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame) (polyConst _))
  have hp' := (((polyBuffer hp start).comp loop).comp polyFirstFrame).comp done
  simp only [Function.comp_def, length_bitEncode_bits, buffer_length] at hp'
  exact hp'

private def state (m r : ℕ) (es acc : Edges) :=
  pack m (List.replicate r false) (pending es) (bitEncode acc)

private theorem state_size (m r : ℕ) (es acc : Edges) :
    2 * (state m r es acc).length + 1 = 4 * m + 4 * r + 4 * (pending es).length +
      2 * (bitEncode acc).length + 7 := by
  simp only [state, pack, List.length_append, length_delimit, List.length_replicate]; omega

private theorem tests_cons (m : ℕ) (e : ℕ × ℕ) (es : Edges) :
    tests m (checks (e :: es)) = batch m e.1 e.2 ++ tests (m + 12) (checks es) := by
  have cons : checks (e :: es) =
      checkColor e 0 :: checkColor e 1 :: checkColor e 2 :: checks es := rfl
  have one : checks [e] = [checkColor e 0, checkColor e 1, checkColor e 2] := rfl
  rw [cons, batch, show (e.1, e.2) = e from rfl, one]
  simp only [tests, List.append_nil, List.append_assoc]

private theorem step_edge (m : ℕ) (e : ℕ × ℕ) (es acc : Edges) :
    step (state m 0 (e :: es) acc) = state (m + 12) 0 es (acc ++ batch m e.1 e.2) := by
  have hn : (pending (e :: es)).isEmpty = false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro h; have he := congrArg List.length h
    simp [pending, length_delimit] at he
  simp only [state, pack, step, firstFrame_delimit, afterFrame_delimit, List.length_replicate,
    List.replicate_zero, List.isEmpty_nil, hn, Bool.false_eq_true, ↓reduceIte]
  simp only [pending, firstFrame_delimit, afterFrame_delimit, List.length_replicate,
    bitEncode_eq_flatMap, List.flatMap_append]

private theorem run_edges (b k m : ℕ) (es acc : Edges) (hk : es.length ≤ k)
    (hb : 4 * (m + 12 * es.length) + 4 * (pending es).length +
      2 * (bitEncode (acc ++ tests m (checks es))).length + 7 ≤ b) :
    run b k (state m 0 es acc) = state (m + 12 * es.length) 0 [] (acc ++ tests m (checks es)) := by
  induction es generalizing k m acc with
  | nil =>
    have room : 2 * (state m 0 [] acc).length + 1 ≤ b := by
      rw [state_size]
      simpa [tests, checks] using hb
    have stop : advance (buffer b (state m 0 [] acc)) = buffer b (state m 0 [] acc) := by
      rw [advance, buffer_length, read_buffer room]
      simp [step, state, pack, pending]
    rw [run, Function.iterate_fixed stop, read_buffer room]
    simp [checks, tests]
  | cons e es ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have room : 2 * (state m 0 (e :: es) acc).length + 1 ≤ b := by
        rw [state_size]
        simp only [bitEncode_eq_flatMap, List.flatMap_append, List.length_append] at hb ⊢
        omega
      rw [run_succ room, step_edge, tests_cons, ← List.append_assoc,
        show m + 12 * (e :: es).length = m + 12 + 12 * es.length by rw [List.length_cons]; omega]
      apply ih k _ _ (by simpa using hk)
      rw [tests_cons, ← List.append_assoc, List.length_cons, pending, List.length_append,
        List.length_append] at hb
      omega

private theorem run_vertices (b k n r : ℕ) (es : Edges)
    (hb : 4 * base (n + r) + 4 * r + 4 * (pending es).length +
      2 * (bitEncode (vertices (n + r))).length + 7 ≤ b) :
    run b (k + r) (state (base n) r es (vertices n)) =
      run b k (state (base (n + r)) 0 es (vertices (n + r))) := by
  have pre (v l : ℕ) : (bitEncode (vertices v)).length ≤ (bitEncode (vertices (v + l))).length := by
    induction l with
    | zero => exact le_rfl
    | succ l ih =>
      rw [← Nat.add_assoc, vertices]
      simp only [bitEncode_eq_flatMap, List.flatMap_append, List.length_append] at ih ⊢
      omega
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    have room : 2 * (state (base n) (r + 1) es (vertices n)).length + 1 ≤ b := by
      rw [state_size]; have := pre n (r + 1); unfold base at *; omega
    have next : step (state (base n) (r + 1) es (vertices n)) =
        state (base (n + 1)) r es (vertices (n + 1)) := by
      rw [vertices, show base (n + 1) = base n + 4 by unfold base; omega]
      simp only [step, state, pack, firstFrame_delimit, afterFrame_delimit, List.length_replicate,
        List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
        bitEncode_eq_flatMap, List.flatMap_append]
    rw [← Nat.add_assoc, run_succ room, next, show n + (r + 1) = n + 1 + r by omega]
    apply ih; rw [show n + 1 + r = n + (r + 1) by omega]; omega

-- There are six initial edges, seven per vertex and twenty-seven per edge. The unary
-- input length bounds both counts, and each output endpoint has at most its value in bits.
private theorem convert_correct (n : ℕ) (es : Edges)
    (hg : Good (target n es).1 (target n es).2.1) :
    convertGraph (encodeE n es) = bitEncode (target n es) := by
  let L := (encodeE n es).length
  let b := capacity (encodeE n es)
  let N := base n + 12 * es.length
  let out := vertices n ++ tests (base n) (checks es)
  have input : n + es.length ≤ L ∧ (pending es).length ≤ 2 * L := by
    clear hg
    dsimp [L, encodeE]
    induction es with
    | nil => simp [pending]
    | cons e es ih =>
      simp only [pending, List.flatMap_cons, List.length_append, length_delimit,
        List.length_replicate, List.length_cons, List.length_nil] at ih ⊢
      omega
  have vlen (i : ℕ) : (vertices i).length = 6 + 7 * i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [vertices, List.length_append, ih, show (vertex (base i)).length = 7 from rfl]
      omega
  have tlen (ts : List Test) (m : ℕ) : (tests m ts).length = 9 * ts.length := by
    induction ts generalizing m with
    | nil => rfl
    | cons t ts ih =>
      rw [tests, List.length_append, ih, List.length_cons,
        show (tile m ++ pins m t).length = 9 from rfl]
      omega
  have olen : out.length = 6 + 7 * n + 27 * es.length := by
    unfold out
    rw [List.length_append, vlen, tlen, checks_length]; omega
  have bits : (bitEncode out).length ≤ out.length * (6 * N + 3) := by
    rw [bitEncode_eq_flatMap, List.length_flatMap]
    let size (e : ℕ × ℕ) := (delimit (bitEncode e)).length
    have h := List.sum_le_length_nsmul (out.map size) (6 * N + 3) (by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      have he' : e.1 < e.2 ∧ e.2 < N := hg.2 e he
      dsimp only [size]
      rw [length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
      have hu : e.1.size ≤ e.1 := Nat.size_le.mpr Nat.lt_two_pow_self
      have hv : e.2.size ≤ e.2 := Nat.size_le.mpr Nat.lt_two_pow_self
      omega)
    rw [List.length_map, smul_eq_mul] at h
    exact h
  have bound : 4 * N + 4 * n + 4 * (pending es).length + 2 * (bitEncode out).length + 7 ≤ b := by
    have hn : N ≤ 12 * (L + 1) := by unfold N base; omega
    have hl : out.length ≤ 27 * (L + 1) := by omega
    have h := bits.trans (Nat.mul_le_mul hl (show 6 * N + 3 ≤ 75 * (L + 1) by omega))
    change _ ≤ 5000 * (L + 1) ^ 2
    nlinarith [input.1, input.2]
  have vert : (bitEncode (vertices n)).length ≤ (bitEncode out).length := by
    simp [out, bitEncode_eq_flatMap, List.flatMap_append]
  have start : init (encodeE n es) = state (base 0) n es (vertices 0) := by
    rw [init, framed, firstFrame_delimit, afterFrame_delimit]; rfl
  have fuel : n + es.length ≤ 3 * b + 1 := by unfold N base at bound; omega
  let k := 3 * b + 1 - n
  have steps : 3 * capacity (encodeE n es) + 1 = k + n := by
    change 3 * b + 1 = _; unfold k; omega
  rw [convertGraph, start, steps,
    run_vertices b k 0 n es (by rw [Nat.zero_add]; unfold N at bound; omega), Nat.zero_add,
    run_edges b k (base n) es (vertices n) (by unfold k; omega) (by
      change 4 * N + _ + 2 * (bitEncode out).length + 7 ≤ b; omega)]
  simp only [finish, state, pack, firstFrame_delimit, afterFrame_delimit, List.length_replicate]
  rfl

/-- **SAT reduces to PARTITION INTO PERFECT MATCHINGS with `K = 2`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT16], comment; Schaefer (1978);
Demaine, Karntikoon and Pitimanaaree (2025). -/
public theorem satDec_polyManyOneRed_partitionIntoPerfectMatchingsTwo :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoPerfectMatchingsTwoDec := by
  refine ⟨convertGraph ∘ reduceCol, isPolyTime_reduceCol.comp polyConvert, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have ends : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  obtain ⟨hg, hf⟩ := target_spec n es ends
  have hw : WellFormed (target n es) := by
    refine ⟨⟨⟨hg.1, fun e he => ?_⟩, show 0 < 2 by decide, ?_⟩, rfl⟩
    · obtain ⟨h, h'⟩ := hg.2 e he
      exact ⟨h.trans h', h', h.ne, fun hr => h.not_ge ((hg.2 _ hr).1.le)⟩
    · simp only [target, base]; omega
  apply Bool.eq_iff_iff.mpr
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, convert_correct n es hg,
    col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb, and_iff_right ends]
  simp only [partitionIntoPerfectMatchingsTwoDec, bitDecode_bitEncode, decide_eq_true_eq,
    hw, hf, true_and]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwo
