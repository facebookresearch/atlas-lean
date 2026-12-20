/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UpperDominationDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to UPPER DOMINATION

The reduction replaces each vertex of an independent-set instance on `n` vertices by
more than `n` independent copies. An independent set lifts to all its copies. In a minimal
dominating set, the blocks containing at least two selected copies project to an independent
set, and all other blocks contribute at most `n` vertices in total.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UpperDomination

open DominatingSet (DominatingSetInstance Graph)
open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal
open CliqueCorrect CliqueReduction
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polySize polyConst polyLengthLe)

private abbrev Edges := List (ℕ × ℕ)

private def label (t u i : ℕ) := i + t * u

private def liftEdge (t : ℕ) (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (label t p.1.1 p.2.1, label t p.1.2 p.2.2)

private def edges (t : ℕ) (es : Edges) : Edges :=
  (es ×ˢ (List.range t ×ˢ List.range t)).map (liftEdge t)

private def target (n k t : ℕ) (es : Edges) : DominatingSetInstance :=
  (n * t, edges t es, k * t)

private theorem coordinates {t u v i j : ℕ} (hi : i < t) (hj : j < t)
    (h : label t u i = label t v j) : u = v ∧ i = j := by
  have coords (a b : ℕ) (hb : b < t) :
      label t a b / t = a ∧ label t a b % t = b :=
    (Nat.div_mod_unique (by omega)).mpr ⟨rfl, hb⟩
  have hc := coords u i hi
  rw [h] at hc
  exact ⟨hc.1.symm.trans (coords v j hj).1, hc.2.symm.trans (coords v j hj).2⟩

private theorem label_lt {t u v i j : ℕ} (hi : i < t) (huv : u < v) :
    label t u i < label t v j := by
  have h := Nat.mul_le_mul_left t huv
  rw [Nat.mul_succ] at h
  unfold label
  omega

private theorem goodEdges {n t : ℕ} {es : Edges} (hd : es.Nodup)
    (hb : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (k : ℕ) :
    DominatingSet.WellFormed (n * t, edges t es, k) := by
  have bound {a b : ℕ} (hm : (a, b) ∈ edges t es) : a < b ∧ b < n * t := by
    obtain ⟨⟨⟨u, v⟩, i, j⟩, hp, he⟩ := List.mem_map.mp hm
    simp only [List.mem_product, List.mem_range] at hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨huv, hv⟩ := hb _ hp.1
    exact ⟨label_lt hp.2.1 huv, by simpa [label, Nat.mul_comm] using
      (label_lt (j := 0) hp.2.2 hv)⟩
  refine ⟨List.Nodup.map_on ?_ (hd.product (List.nodup_range.product List.nodup_range)), ?_⟩
  · rintro ⟨⟨u, v⟩, i, j⟩ hp ⟨⟨a, b⟩, c, d⟩ hq h
    simp only [List.mem_product, List.mem_range] at hp hq
    obtain ⟨rfl, rfl⟩ := coordinates hp.2.1 hq.2.1 (Prod.mk.inj h).1
    obtain ⟨rfl, rfl⟩ := coordinates hp.2.2 hq.2.2 (Prod.mk.inj h).2
    rfl
  · rintro ⟨a, b⟩ hm
    have h := bound hm
    exact ⟨h.1.trans h.2, h.2, h.1.ne, fun hr => h.1.not_gt (bound hr).1⟩

private theorem mem_edges {n t : ℕ} {es : Edges} (u v : Fin n) (i j : Fin t) :
    (label t u i, label t v j) ∈ edges t es ↔ (u.val, v.val) ∈ es := by
  constructor
  · intro hm
    obtain ⟨⟨⟨a, b⟩, c, d⟩, hp, h⟩ := List.mem_map.mp hm
    simp only [List.mem_product, List.mem_range] at hp
    obtain ⟨rfl, _⟩ := coordinates hp.2.1 i.isLt (Prod.mk.inj h).1
    obtain ⟨rfl, _⟩ := coordinates hp.2.2 j.isLt (Prod.mk.inj h).2
    exact hp.1
  · intro h
    exact List.mem_map.mpr ⟨((u, v), (i, j)), by simp [h], rfl⟩

private theorem adj_copies {n t k : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (x y : Fin n × Fin t) :
    (Graph (n * t, edges t es, k)).Adj (finProdFinEquiv x) (finProdFinEquiv y) ↔
      (edgeGraph n es).Adj x.1 y.1 := by
  change (_ ≠ _ ∧ ((label t x.1 x.2, label t y.1 y.2) ∈ edges t es ∨
    (label t y.1 y.2, label t x.1 x.2) ∈ edges t es)) ↔ _
  rw [mem_edges, mem_edges]
  constructor
  · rintro ⟨_, he⟩
    refine ⟨?_, he⟩
    rintro h
    rcases he with h' | h' <;> have := (hb _ h').1 <;> simp_all
  · exact fun ⟨h, he⟩ => ⟨fun eq => h (congrArg Prod.fst (finProdFinEquiv.injective eq)), he⟩

private theorem lift_independent {n t k : ℕ} {G : SimpleGraph (Fin n)}
    {H : SimpleGraph (Fin (n * t))}
    (hadj : ∀ x y : Fin n × Fin t, H.Adj (finProdFinEquiv x) (finProdFinEquiv y) ↔
      G.Adj x.1 y.1) {s : Finset (Fin n)} (hs : G.IsNIndepSet k s) :
    ∃ S : Finset (Fin (n * t)), k * t ≤ S.card ∧ Minimal H.IsDominating (S : Set _) := by
  classical
  let T := (s ×ˢ (Finset.univ : Finset (Fin t))).map finProdFinEquiv.toEmbedding
  have hT : H.IsIndepSet (T : Set _) := by
    intro a ha b hb _ he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    have h := (hadj x y).mp he
    exact hs.isIndepSet (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hy).1 h.ne h
  obtain ⟨S, hm⟩ := H.maximumIndepSet_exists
  refine ⟨S, ?_, ?_, ?_⟩
  · simpa [T, hs.card_eq] using hm.2 T hT
  · intro v
    by_cases hv : v ∈ S
    · exact Or.inl hv
    right
    by_contra! h
    have hind : H.IsIndepSet (insert v (↑S : Set _)) := by
      rw [H.isIndepSet_iff, Set.pairwise_insert]
      exact ⟨hm.isIndepSet, fun u hu _ => ⟨fun e => h u hu e.symm, h u hu⟩⟩
    exact hv ((hm.isMaximalIndepSet S).2 hind (Set.subset_insert v _) (Set.mem_insert v _))
  · intro U hu hsub v hv
    by_contra hn
    obtain ⟨u, hU, he⟩ := (hu v).resolve_left hn
    exact hm.isIndepSet (hsub hU) hv he.ne he

private theorem project_independent {n k t : ℕ} (ht : n < t) {G : SimpleGraph (Fin n)}
    {H : SimpleGraph (Fin (n * t))}
    (hadj : ∀ x y : Fin n × Fin t, H.Adj (finProdFinEquiv x) (finProdFinEquiv y) ↔
      G.Adj x.1 y.1) {S : Finset (Fin (n * t))} (hs : k * t ≤ S.card)
    (hm : Minimal H.IsDominating (S : Set _)) : ∃ s, G.IsNIndepSet k s := by
  classical
  let base (v : Fin (n * t)) : Fin n := (finProdFinEquiv.symm v).1
  have edge (u v) : H.Adj u v ↔ G.Adj (base u) (base v) := by
    simpa only [Equiv.apply_symm_apply, base] using
      hadj (finProdFinEquiv.symm u) (finProdFinEquiv.symm v)
  let B := Finset.univ.filter fun a => ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ base u = a ∧ base v = a
  have independent : G.IsIndepSet (B : Set _) := by
    intro a ha b hb _ hab
    obtain ⟨u, hu, v, hv, huv, hua, hva⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨w, hw, _, _, _, hwb, _⟩ := (Finset.mem_filter.mp hb).2
    have hwu : H.Adj w u := (edge w u).mpr (by rw [hwb, hua]; exact hab.symm)
    have dom : H.IsDominating {x | x ∈ S ∧ x ≠ u} := by
      intro x
      rcases hm.1 x with hx | ⟨y, hy, hyx⟩
      · by_cases h : x = u
        · subst x; exact Or.inr ⟨w, ⟨hw, hwu.ne⟩, hwu⟩
        · exact Or.inl ⟨hx, h⟩
      · by_cases h : y = u
        · subst y
          exact Or.inr ⟨v, ⟨hv, huv.symm⟩, (edge v x).mpr (by
            rw [hva, ← hua]; exact (edge u x).mp hyx)⟩
        · exact Or.inr ⟨y, ⟨hy, h⟩, hyx⟩
    exact (hm.2 dom (fun _ h => h.1) hu).2 rfl
  let light := S.filter fun v => base v ∉ B
  have hlight : light.card ≤ n := by
    have hinj : Set.InjOn base (↑light) := by
      intro u hu v hv h
      by_contra hne
      exact (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        u, (Finset.mem_filter.mp hu).1, v, (Finset.mem_filter.mp hv).1, hne, rfl, h.symm⟩)
    simpa using Finset.card_le_card_of_injOn base (fun _ _ => Finset.mem_univ _) hinj
  let allCopies := (B ×ˢ (Finset.univ : Finset (Fin t))).map finProdFinEquiv.toEmbedding
  have cover : S ⊆ allCopies ∪ light := by
    intro v hv
    by_cases h : base v ∈ B
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨finProdFinEquiv.symm v,
        Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩, finProdFinEquiv.apply_symm_apply v⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, h⟩)
  have bound := hs.trans ((Finset.card_le_card cover).trans (Finset.card_union_le ..))
  simp only [allCopies, Finset.card_map, Finset.card_product, Finset.card_univ,
    Fintype.card_fin] at bound
  have hk : k ≤ B.card := by
    by_contra! h
    have := Nat.mul_le_mul_right t h
    rw [Nat.succ_mul] at this
    omega
  obtain ⟨s, hsub, hc⟩ := Finset.exists_subset_card_eq hk
  exact ⟨s, independent.mono (by exact_mod_cast hsub), hc⟩

/-! ### Emitting lists of edges in polynomial time -/

-- The same traversal consumes unary counters one bit at a time and edge lists one frame at a
-- time. Prepending chunks while traversing lets a decreasing counter emit indices in order.
private def collect (next : Bits → Bits) (chunk : Bits → Bits → Bits) (c r : Bits) : Bits :=
  if _h : (next r).length < r.length then collect next chunk c (next r) ++ chunk c r else []
termination_by r.length

private noncomputable def store (q : Polynomial ℕ) (c r out : Bits) :=
  delimit c ++ (delimit r ++ (delimit
    (List.replicate ((Polynomial.X * q).eval (delimit c ++ r).length) false) ++ out))

private def output (s : Bits) := afterFrame (afterFrame (afterFrame s))

private noncomputable def advance (q : Polynomial ℕ) (next : Bits → Bits)
    (chunk : Bits → Bits → Bits) (s : Bits) :=
  let c := firstFrame s
  let r := firstFrame (afterFrame s)
  store q c (next r) (chunk c r ++ output s)

private noncomputable def tick (q : Polynomial ℕ) (next : Bits → Bits)
    (chunk : Bits → Bits → Bits) (s : Bits) :=
  let r := firstFrame (afterFrame s)
  if decide (r.length ≤ (next r).length) then s
  else if decide ((advance q next chunk s).length ≤ s.length) then advance q next chunk s else s

private theorem collect_run (q : Polynomial ℕ) (next : Bits → Bits) (chunk : Bits → Bits → Bits)
    (c : Bits) (hq : ∀ r, (chunk c r).length ≤ q.eval (delimit c ++ r).length)
    (fuel : ℕ) (r acc : Bits) (hf : r.length ≤ fuel) :
    output ((tick q next chunk)^[fuel] (store q c r acc)) = collect next chunk c r ++ acc := by
  induction fuel generalizing r acc with
  | zero =>
    have hr : r = [] := List.length_eq_zero_iff.mp (by omega)
    subst r
    simp [collect, output, store]
  | succ fuel ih =>
    by_cases h : (next r).length < r.length
    · let m := (delimit c ++ r).length
      let l := (delimit c ++ next r).length
      have hl : l + 1 ≤ m := by simp only [l, m, List.length_append]; omega
      have pay : l * q.eval l + (chunk c r).length ≤ m * q.eval m := by
        calc
          _ ≤ l * q.eval m + q.eval m :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (TM2Composition.eval_mono _ (by omega))) (hq r)
          _ = (l + 1) * q.eval m := (Nat.succ_mul ..).symm
          _ ≤ _ := Nat.mul_le_mul_right _ hl
      have len : (store q c (next r) (chunk c r ++ acc)).length ≤ (store q c r acc).length := by
        simp only [store, List.length_append, length_delimit, List.length_replicate,
          Polynomial.eval_mul, Polynomial.eval_X]
        simp only [l, m, List.length_append, length_delimit] at pay
        omega
      have step : tick q next chunk (store q c r acc) = store q c (next r) (chunk c r ++ acc) := by
        have ha : advance q next chunk (store q c r acc) =
            store q c (next r) (chunk c r ++ acc) := by simp [advance, store, output]
        rw [tick, ite_eq_right (by simp [store, Nat.not_le_of_gt h]), ha,
          ite_eq_left (decide_eq_true len)]
      conv_rhs => rw [collect, dite_eq_left h]
      rw [Function.iterate_succ_apply, step, ih _ _ (by omega), List.append_assoc]
    · have fix : tick q next chunk (store q c r acc) = store q c r acc := by
        simp [tick, store, Nat.le_of_not_gt h]
      rw [Function.iterate_fixed fix, collect, dite_eq_right h, List.nil_append]
      simp [store, output]

private theorem polyCollect {next : Bits → Bits} {chunk : Bits → Bits → Bits}
    (hn : IsPolyTime next) (hb : ∀ {a b : Bits → Bits}, IsPolyTime a → IsPolyTime b →
      IsPolyTime fun x => chunk (a x) (b x)) {c r : Bits → Bits}
    (hc : IsPolyTime c) (hr : IsPolyTime r) :
    IsPolyTime fun x => collect next chunk (c x) (r x) := by
  obtain ⟨q, hq⟩ := (hb polyFirstFrame polyAfterFrame).length_bound
  have save {a b d : Bits → Bits} (ha : IsPolyTime a) (ht : IsPolyTime b) (hd : IsPolyTime d) :
      IsPolyTime fun s => store q (a s) (b s) (d s) :=
    polyPack ha (polyPack ht (polyPack ((polyPack ha ht).comp (polySize (Polynomial.X * q))) hd))
  have hi : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have counter := polyAfterFrame.comp polyFirstFrame
  have hout : IsPolyTime output := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have ha : IsPolyTime (advance q next chunk) := save polyFirstFrame (counter.comp hn)
    (polyAppend (hb polyFirstFrame counter) hout)
  have ht : IsPolyTime (tick q next chunk) :=
    polyIte ((polyPair (counter.comp hn) counter).comp polyLengthLe) hi
      (polyIte ((polyPair hi ha).comp polyLengthLe) ha hi)
  have loop := ht.iterate 0 (fun s => by
    simp only [length_bitEncode_bits, tick, decide_eq_true_eq]
    split_ifs <;> omega)
  convert ((save hc hr (polyConst [])).comp loop).comp hout using 2 with x
  exact ((collect_run q next chunk (c x) (fun b => by simpa using hq (delimit (c x) ++ b))
    _ _ [] (by simp [length_bitEncode_bits, store, length_delimit]; omega)).trans
      (List.append_nil _)).symm

private theorem polyRange (f : Bits → ℕ → Bits)
    (hf : ∀ {a b : Bits → Bits}, IsPolyTime a → IsPolyTime b →
      IsPolyTime fun s => f (a s) (b s).length)
    {c r : Bits → Bits} (hc : IsPolyTime c) (hr : IsPolyTime r) :
    IsPolyTime fun x => (List.range (r x).length).flatMap (f (c x)) := by
  let chunk (a b : Bits) := f a b.tail.length
  have eqn (a b : Bits) : collect List.tail chunk a b = (List.range b.length).flatMap (f a) := by
    induction b with
    | nil => rw [collect]; simp
    | cons u b ih =>
      rw [collect, dite_eq_left (by simp), List.tail_cons, ih]
      simp [chunk, List.range_succ]
  simp_rw [← eqn]
  exact polyCollect polyTail (fun ha hb => hf ha (hb.comp polyTail)) hc hr

-- The unary-to-binary converter reads just the length of its input stack.
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding Turing Function TM2Program in
private theorem polyLength : IsPolyTime (fun x : Bits => encodeNat x.length) := by
  let c := Cslib.Complexity.PolynomialEncoding.UnaryNat.component false
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, _⟩ := UnaryNat.run_raw x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, U, by simpa [c, S, UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

private def emitPair (w e : Bits) (i j : ℕ) : Bits :=
  delimit (delimit (encodeNat (label w.length (decodeNat (firstFrame e)) i)) ++
    encodeNat (label w.length (decodeNat (afterFrame e)) j))

private def expand (w e : Bits) : Bits :=
  (List.range w.length).flatMap fun i => (List.range w.length).flatMap (emitPair w e i)

private theorem polyExpand {w e : Bits → Bits} (hw : IsPolyTime w) (he : IsPolyTime e) :
    IsPolyTime fun x => expand (w x) (e x) := by
  have hi : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  unfold expand
  apply polyRange (fun x i => (List.range (w x).length).flatMap (emitPair (w x) (e x) i)) _ hi hw
  intro c i hc hi'
  apply polyRange (fun x j => emitPair (w (c x)) (e (c x)) (i x).length j) _ hi (hc.comp hw)
  intro a j ha hj
  have width := (ha.comp (hc.comp hw)).comp polyLength
  have edge := ha.comp (hc.comp he)
  have index {b p : Bits → Bits} (hb : IsPolyTime b) (hp : IsPolyTime p) :
      IsPolyTime fun s =>
        encodeNat (label (w (c (a s))).length (decodeNat (b s)) (p s).length) := by
    simpa only [label, Function.comp_def, decode_encodeNat] using
      polyEncodeAdd (hp.comp polyLength) (polyEncodeMul width hb)
  exact (polyPack (index (edge.comp polyFirstFrame) (ha.comp hi'))
    (index (edge.comp polyAfterFrame) hj)).comp polyDelimit

private def expandEdges (w es : Bits) : Bits :=
  collect afterFrame (fun c r => expand c (firstFrame r)) w es

open Cslib.Complexity.DenseSAT.Converter in
private theorem expandEdges_eq (w : Bits) (es : Edges) :
    expandEdges w (bitEncode es) = bitEncode (edges w.length es.reverse) := by
  induction es with
  | nil => change collect _ _ _ [] = []; rw [collect]; rfl
  | cons e es ih =>
    change collect _ _ _ (delimit (bitEncode e) ++ bitEncode es) = _
    rw [collect, afterFrame_delimit, dite_eq_left (by simp [length_delimit]), firstFrame_delimit]
    change expandEdges w (bitEncode es) ++ _ = _
    rw [ih]
    simp only [edges, bitEncode_eq_flatMap, List.reverse_cons, SProd.sprod, List.product,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
      List.flatMap_map,
      List.flatMap_assoc, List.map_map, Function.comp_apply]
    congr 1
    rcases e with ⟨u, v⟩
    have emit (i : ℕ) : emitPair w (bitEncode (u, v)) i = fun j =>
        delimit (bitEncode (label w.length u i, label w.length v j)) := by
      funext j
      simp only [emitPair, show ∀ a b : ℕ, bitEncode (a, b) = delimit (encodeNat a) ++ encodeNat b
        from fun _ _ => rfl, firstFrame_delimit, afterFrame_delimit, decode_encodeNat]
    simp [expand, emit, liftEdge]

private def yes : DominatingSetInstance := (1, [], 1)

private theorem accept_yes : upperDominationDec (bitEncode yes) = true := by
  classical
  simp only [upperDominationDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨⟨by decide, by simp [yes]⟩, by decide, by decide⟩,
    (Finset.univ : Finset (Fin 1)), by decide, fun _ => Or.inl (Finset.mem_univ _), ?_⟩
  intro T h _ v _
  rcases h v with hv | ⟨_, _, he⟩
  · exact hv
  · exact (he.ne (Subsingleton.elim (α := Fin 1) ..)).elim

private def convert (x : Bits) : Bits :=
  let d := cliqueToDensest x
  let n := firstFrame d
  let es := firstFrame (afterFrame d)
  let k := firstFrame (afterFrame (afterFrame d))
  let w := true :: x
  if k.isEmpty then bitEncode yes else
    delimit (encodeNat (decodeNat n * w.length)) ++
      (delimit (expandEdges w es) ++ encodeNat (decodeNat k * w.length))

private theorem polyConvert : IsPolyTime convert := by
  have hi : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hw : IsPolyTime (fun x : Bits => true :: x) := polyAppend (polyConst [true]) hi
  have hd := isPolyTime_cliqueToDensest
  have hn := hd.comp polyFirstFrame
  have he := (hd.comp polyAfterFrame).comp polyFirstFrame
  have hk := ((hd.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have mulWidth {f : Bits → Bits} (hf : IsPolyTime f) :
      IsPolyTime fun x => encodeNat (decodeNat (f x) * (true :: x).length) := by
    simpa only [Function.comp_def, decode_encodeNat] using polyEncodeMul hf (hw.comp polyLength)
  have lists := polyCollect (chunk := fun c r => expand c (firstFrame r)) polyAfterFrame
    (fun hc hr => polyExpand hc (hr.comp polyFirstFrame)) hw he
  exact polyIte (hk.comp polyIsEmpty) (polyConst _) (polyPack (mulWidth hn)
    (polyPack lists (mulWidth hk)))

private theorem edges_mask (n : ℕ) (f : ℕ × ℕ → Bool) :
    edgesOfBits n ((pairs n).map f) = (pairs n).filter f := by
  unfold edgesOfBits markedEdges
  generalize pairs n = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases h : f p <;> simp [h, ih]

private theorem mask_graph (n : ℕ) (f : ℕ × ℕ → Bool) :
    edgeGraph n ((pairs n).filter f).reverse = toGraph n ((pairs n).map f) := by
  ext u v
  change (u ≠ v ∧ (_ ∈ _ ∨ _ ∈ _)) ↔ u ≠ v ∧ _
  simp only [List.mem_reverse, List.mem_filter, mem_pairs, v.isLt, u.isLt, and_true]
  apply and_congr_right
  intro h
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with huv | hvu
  · simp [huv, huv.not_gt, adjBits_map_pairs _ huv v.isLt]
  · rw [adjBits_comm]
    simp [hvu, hvu.not_gt, adjBits_map_pairs _ hvu u.isLt]

private theorem convert_correct (n k : ℕ) (f : ℕ × ℕ → Bool) :
    let x := encodeKG k n ((pairs n).map f)
    indSetDec x = upperDominationDec (convert x) := by
  classical
  let bs := (pairs n).map f
  let x := encodeKG k n bs
  let t := (true :: x).length
  let es := ((pairs n).filter f).reverse
  have hd : cliqueToDensest x = bitEncode (n, (pairs n).filter f, k, k.choose 2) := by
    simp [x, bs, cliqueToDensest, edges_mask]
  have hdec : convert x = if k = 0 then bitEncode yes else bitEncode (target n k t es) := by
    unfold convert
    rw [hd]
    rw [show bitEncode (n, (pairs n).filter f, k, k.choose 2) = delimit (encodeNat n) ++
      (delimit (bitEncode ((pairs n).filter f)) ++ (delimit (encodeNat k) ++
        encodeNat (k.choose 2))) from rfl]
    simp only [firstFrame_delimit, afterFrame_delimit, decode_encodeNat, expandEdges_eq]
    have hk : (encodeNat k).isEmpty = true ↔ k = 0 := by
      rw [List.isEmpty_iff, ← decodeNat_eq_zero_iff, decode_encodeNat]
    simp only [hk]
    rfl
  change indSetDec x = upperDominationDec (convert x)
  rw [hdec, Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true, and_iff_right (by simp [bs])]
  by_cases hk : k = 0
  · simp only [hk, ite_true, accept_yes, iff_true]
    exact ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩
  have ht : n < t := by simp [t, x, encodeKG]; omega
  have hnd : es.Nodup := List.nodup_reverse.mpr ((pairs_nodup n).filter f)
  have hb (e) (he : e ∈ es) : e.1 < e.2 ∧ e.2 < n := by
    exact mem_pairs.mp (List.mem_filter.mp (List.mem_reverse.mp he)).1
  have adj (a b : Fin n × Fin t) :
      (Graph (target n k t es)).Adj (finProdFinEquiv a) (finProdFinEquiv b) ↔
        (toGraph n bs).Adj a.1 b.1 := by
    rw [← mask_graph]
    exact adj_copies hb a b
  simp only [hk, ite_false, upperDominationDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · rintro ⟨s, hs⟩
    have hkn : k ≤ n := by simpa [hs.card_eq] using s.card_le_univ
    exact ⟨⟨goodEdges hnd hb _, Nat.mul_pos (by omega) (by omega),
      Nat.mul_le_mul_right t hkn⟩, lift_independent adj hs⟩
  · rintro ⟨_, S, hS, hm⟩
    exact project_independent ht adj hS hm

/-- **SAT reduces to UPPER DOMINATION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Cheston, Fricke, Hedetniemi and Jacobs (1990). -/
public theorem satDec_polyManyOneRed_upperDomination :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec upperDominationDec
    := by
  refine ⟨convert ∘ flipKG ∘ reduceClique,
    (isPolyTime_reduceClique.comp isPolyTime_flipKG).comp polyConvert, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, cliqueDec_eq_indSetDec_flipKG]
  simp only [Function.comp_apply, reduceClique]
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact convert_correct 0 1 (fun _ => false)
  | some φ =>
    simp only [toClique, flipKG, decodeKG_encodeKG, cliqueBits, List.map_map]
    exact convert_correct _ _ _

end MetaMathlibExt.Complexity.NPComplete.UpperDomination
