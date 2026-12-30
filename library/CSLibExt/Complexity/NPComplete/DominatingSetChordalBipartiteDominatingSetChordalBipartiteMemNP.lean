/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingSetChordalBipartiteDefs
import Mathlib.Combinatorics.SimpleGraph.Metric
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.FramedCNF.Normalize

/-!
# DOMINATING SET on chordal bipartite graphs belongs to NP

The verifier checks a two-coloring and a cut for every two-edge path. Each cut separates
the ends of the path after deleting the middle vertex, its other neighbors, and the
common neighbors of the ends. A shortest path surviving those deletions would close
an induced cycle of length at least six.

The domination certificate lists the vertices omitted from the dominating set.
An omitted vertex must be an edge endpoint, so the certificate size is polynomial
even when the binary vertex count represents many isolated vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetChordalBipartite

open SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.DominatingSet

private def allowed {V : Type*} (G : SimpleGraph V) (x y z v : V) : Prop :=
  v = x ∨ v = z ∨ v ≠ y ∧ ¬ G.Adj y v ∧ ¬ (G.Adj x v ∧ G.Adj z v)

private def remaining {V : Type*} (G : SimpleGraph V) (x y z : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ allowed G x y z u ∧ allowed G x y z v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem cycle_adj_ordered {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (hij : i.val ≤ j.val) :
    (cycleGraph n).Adj i j ↔ i.val + 1 = j.val ∨ i.val = 0 ∧ j.val + 1 = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add', Fin.ext_iff, Fin.ext_iff,
    Fin.val_add_eq_ite, Fin.val_add_eq_ite]
  have hOne : ((1 : Fin (m + 2))).val = 1 := rfl
  rw [hOne]
  have hi := i.isLt
  have hj := j.isLt
  split <;> split <;> omega

private theorem shortest_gap {V : Type*} {H : SimpleGraph V} {x z : V}
    {p : H.Walk x z} (hp : p.length = H.dist x z) {i j : ℕ} (hi : i ≤ j)
    (hj : j ≤ p.length) (q : H.Walk (p.getVert i) (p.getVert j)) :
    j ≤ i + q.length := by
  have h := H.dist_le (((p.take i).append q).append (p.drop j))
  rw [← hp, Walk.length_append, Walk.length_append, Walk.take_length, Walk.drop_length,
    min_eq_left (hi.trans hj)] at h
  omega

private theorem long_remaining_walk {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : x ≠ z)
    (p : (remaining G x y z).Walk x z) : 4 ≤ p.length := by
  have same : c x = c z := by
    have h₁ := c.valid hxy
    have h₂ := c.valid hyz
    simp only [ne_eq, Fin.ext_iff] at h₁ h₂ ⊢
    have hx := (c x).isLt
    have hy := (c y).isLt
    have hz := (c z).isLt
    omega
  by_contra h
  have casesLen : p.length = 0 ∨ p.length = 1 ∨ p.length = 2 ∨ p.length = 3 := by omega
  rcases casesLen with h₀ | h₁ | h₂ | h₃
  · exact hxz (p.getVert_zero.symm.trans (p.getVert_of_length_le (by omega)))
  · have e := p.adj_getVert_succ (i := 0) (by omega)
    rw [p.getVert_zero, show 0 + 1 = p.length by omega] at e
    exact c.valid e.1 (same.trans (congrArg c p.getVert_length).symm)
  · have e := p.adj_getVert_succ (i := 0) (by omega)
    have f := p.adj_getVert_succ (i := 1) (by omega)
    rw [p.getVert_zero] at e
    rw [show 1 + 1 = p.length by omega, p.getVert_length] at f
    rcases e.2.2 with he | he | he
    · exact e.1.ne he.symm
    · exact f.1.ne he
    · exact he.2.2 ⟨e.1, f.1.symm⟩
  · have e := p.adj_getVert_succ (i := 0) (by omega)
    have f := p.adj_getVert_succ (i := 1) (by omega)
    have g := p.adj_getVert_succ (i := 2) (by omega)
    rw [p.getVert_zero] at e
    rw [show 2 + 1 = p.length by omega, p.getVert_length] at g
    simp only [Nat.reduceAdd] at e f g
    have h₁ := c.valid e.1
    have h₂ := c.valid f.1
    have h₃ := c.valid g.1
    simp only [ne_eq, Fin.ext_iff] at h₁ h₂ h₃ same
    have h₄ := (c (p.getVert 1)).isLt
    have h₅ := (c (p.getVert 2)).isLt
    have hx := (c x).isLt
    have hz := (c z).isLt
    omega

private theorem reachable_gives_cycle {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : x ≠ z)
    (h : (remaining G x y z).Reachable x z) :
    ∃ n, 6 ≤ n ∧ (cycleGraph n).IsIndContained G := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  have hl := long_remaining_walk c hxy hyz hxz p
  have usable (j : ℕ) (hj : j ≤ p.length) : allowed G x y z (p.getVert j) := by
    by_cases he : j = p.length
    · rw [he, p.getVert_length]
      exact Or.inr (Or.inl rfl)
    · exact (p.adj_getVert_succ (show j < p.length by omega)).2.1
  have unique (i j : ℕ) (hi : i ≤ j) (hj : j ≤ p.length)
      (he : p.getVert i = p.getVert j) : i = j := by
    have hgap := shortest_gap hp hi hj (Walk.nil.copy rfl he)
    simp at hgap
    omega
  let f (i : Fin (p.length + 2)) := if i.val ≤ p.length then p.getVert i.val else y
  have ordered (i j : Fin (p.length + 2)) (hij : i.val ≤ j.val) :
      ((cycleGraph (p.length + 2)).Adj i j ↔ G.Adj (f i) (f j)) ∧
      (f i = f j → i = j) := by
    have hi := i.isLt
    have hj := j.isLt
    rw [cycle_adj_ordered (by omega) hij]
    by_cases hjp : j.val ≤ p.length
    · have hip := hij.trans hjp
      simp only [f, hip, hjp, ↓reduceIte]
      constructor
      · constructor
        · rintro (hs | hs)
          · simpa only [hs] using (p.adj_getVert_succ (show i.val < p.length by omega)).1
          · omega
        · intro he
          have hs := shortest_gap hp hij hjp
            (Adj.toWalk ⟨he, usable i.val hip, usable j.val hjp⟩)
          change j.val ≤ i.val + 1 at hs
          have hne : i.val ≠ j.val := fun e => he.ne (congrArg p.getVert e)
          exact Or.inl (by omega)
      · intro he
        exact Fin.ext (unique _ _ hij hjp he)
    · have hjlast : j.val = p.length + 1 := by omega
      by_cases hip : i.val ≤ p.length
      · simp only [f, hip, hjp, ↓reduceIte]
        constructor
        · constructor
          · rintro (hs | hs)
            · have hil : i.val = p.length := by omega
              simpa [hil] using hyz.symm
            · simpa [hs.1] using hxy
          · intro he
            rcases usable i.val hip with hx | hz | hv
            · have heq := unique 0 i.val (Nat.zero_le _) hip (by simpa using hx.symm)
              exact Or.inr ⟨heq.symm, by omega⟩
            · have heq := unique i.val p.length hip le_rfl (by simpa using hz)
              exact Or.inl (by omega)
            · exact False.elim (hv.2.1 he.symm)
        · intro he
          rcases usable i.val hip with hx | hz | hv
          · exact (hxy.ne (hx.symm.trans he)).elim
          · exact (hyz.ne (he.symm.trans hz)).elim
          · exact (hv.1 he).elim
      · have hie : i = j := Fin.ext (by omega)
        subst j
        simp only [f, hip, ↓reduceIte, SimpleGraph.irrefl, iff_false, imp_self, and_true]
        omega
  refine ⟨p.length + 2, by omega, ⟨⟨⟨f, ?_⟩, ?_⟩⟩⟩
  · intro i j h
    rcases le_total i.val j.val with hij | hij
    · exact (ordered i j hij).2 h
    · exact ((ordered j i hij).2 h.symm).symm
  · intro i j
    rcases le_total i.val j.val with hij | hij
    · exact (ordered i j hij).1.symm
    · exact (G.adj_comm _ _).trans ((ordered j i hij).1.symm.trans
        ((cycleGraph _).adj_comm _ _))

private theorem no_cycle_iff_separated {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) :
    (∀ n, 6 ≤ n → ¬ (cycleGraph n).IsIndContained G) ↔
      ∀ x y z, G.Adj x y → G.Adj y z → x ≠ z → ¬ (remaining G x y z).Reachable x z := by
  refine ⟨?_, ?_⟩
  · intro hn x y z hxy hyz hxz h
    obtain ⟨k, hk, hf⟩ := reachable_gives_cycle c hxy hyz hxz h
    exact hn k hk hf
  · intro h n hn ⟨f⟩
    let v (j : ℕ) (hj : j < n) := f (⟨j, hj⟩ : Fin n)
    let x := v 0 (by omega)
    let y := v (n - 1) (by omega)
    let z := v (n - 2) (by omega)
    have adj {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≤ b) :
        G.Adj (v a ha) (v b hb) ↔ a + 1 = b ∨ a = 0 ∧ b + 1 = n :=
      f.map_rel_iff.trans (cycle_adj_ordered (by omega) hab)
    have hxy : G.Adj x y := (adj _ _ (Nat.zero_le _)).2 (Or.inr ⟨rfl, by omega⟩)
    have hyz : G.Adj y z := ((adj _ _ (by omega)).2 (Or.inl (by omega))).symm
    have hxz : x ≠ z := fun he => by
      have he' := congrArg Fin.val (f.injective he)
      change 0 = n - 2 at he'
      omega
    have permitted (j : ℕ) (hj : j ≤ n - 2) : allowed G x y z (v j (by omega)) := by
      by_cases hzero : j = 0
      · exact Or.inl (by subst j; rfl)
      by_cases hlast : j = n - 2
      · exact Or.inr (Or.inl (by subst j; rfl))
      refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
      · intro he
        have he' := congrArg Fin.val (f.injective he)
        change j = n - 1 at he'
        omega
      · intro he
        have := (adj _ _ (by omega)).1 he.symm
        omega
      · rintro ⟨hx, hz⟩
        have := (adj _ _ (Nat.zero_le _)).1 hx
        have := (adj _ _ hj).1 hz.symm
        omega
    have path (j : ℕ) (hj : j ≤ n - 2) : (remaining G x y z).Reachable x (v j (by omega)) := by
      induction j with
      | zero => exact Reachable.rfl
      | succ j ih =>
        have e : G.Adj (v j (by omega)) (v (j + 1) (by omega)) :=
          (adj _ _ (by omega)).2 (Or.inl rfl)
        exact (ih (by omega)).trans
          (Adj.reachable ⟨e, permitted j (by omega), permitted (j + 1) hj⟩)
    exact h x y z hxy hyz hxz (path (n - 2) le_rfl)

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool
private abbrev Edge := ℕ × ℕ
private abbrev Cut := ℕ × ℕ × ℕ × List ℕ
private abbrev Certificate := List Edge × List ℕ × ℕ × List Cut

/-! The verifier operates on frames. A projection or test carries its interpretation on
any encoding that decodes, including noncanonical encodings of natural numbers. -/

private structure Reader (A B : Type) [BitstringEncoding A] [BitstringEncoding B] where
  get : A → B
  run : Bits → Bits
  poly : IsPolyTime run
  decode {s a} : bitDecode s = some a → bitDecode (run s) = some (get a)

private structure Check (A : Type) [BitstringEncoding A] where
  accepts : A → Prop
  run : Bits → Bool
  poly : IsPolyTime run
  spec {s a} : bitDecode s = some a → (run s = true ↔ accepts a)

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private theorem decode_packed (x w : Bits) :
    bitDecode (α := A × B) (delimit x ++ w) =
      (bitDecode (α := A) x).bind fun a => (bitDecode (α := B) w).map (a, ·) := by
  simp only [bitDecode_prod_eq (α := A) (β := B), undelimit_delimit, Option.bind_some]

private def Reader.input : Reader A A :=
  ⟨id, id, polyFromRaw (polyBlocks [] (fun b => [b]) (fun _ => [])) unframeBits_encode, id⟩

private def Reader.left (r : Reader A (B × C)) : Reader A B :=
  ⟨fun a => (r.get a).1, firstFrame ∘ r.run, r.poly.comp polyFirstFrame,
    fun h => (decode_pair_fields (r.decode h)).1⟩

private def Reader.right (r : Reader A (B × C)) : Reader A C :=
  ⟨fun a => (r.get a).2, afterFrame ∘ r.run, r.poly.comp polyAfterFrame,
    fun h => (decode_pair_fields (r.decode h)).2⟩

private def Reader.constant (b : B) : Reader A B :=
  ⟨fun _ => b, fun _ => bitEncode b, polyConst _, fun _ => bitDecode_bitEncode _⟩

private def Reader.pair (r : Reader A B) (t : Reader A C) : Reader A (B × C) :=
  ⟨fun a => (r.get a, t.get a), fun s => delimit (r.run s) ++ t.run s, polyPack r.poly t.poly,
    fun h => by
      simp [decode_packed, r.decode h, t.decode h]⟩

private def Reader.lift (r : Reader A B) : Reader (A × C) B :=
  ⟨fun p => r.get p.1, r.run ∘ firstFrame, polyFirstFrame.comp r.poly,
    fun h => r.decode (decode_pair_fields h).1⟩

private def Reader.plus (r t : Reader A ℕ) : Reader A ℕ :=
  ⟨fun a => r.get a + t.get a, fun s => encodeNat (decodeNat (r.run s) + decodeNat (t.run s)),
    polyEncodeAdd r.poly t.poly, fun h => by
      rw [Option.some.inj (r.decode h), Option.some.inj (t.decode h)]
      exact bitDecode_bitEncode _⟩

private def Check.and (p q : Check A) : Check A :=
  ⟨fun a => p.accepts a ∧ q.accepts a, fun s => p.run s && q.run s,
    IsPolyTime.combine Bool.and p.poly q.poly,
    fun h => by rw [Bool.and_eq_true, p.spec h, q.spec h]⟩

private def Check.or (p q : Check A) : Check A :=
  ⟨fun a => p.accepts a ∨ q.accepts a, fun s => p.run s || q.run s,
    IsPolyTime.combine Bool.or p.poly q.poly,
    fun h => by rw [Bool.or_eq_true, p.spec h, q.spec h]⟩

private def Check.not (p : Check A) : Check A :=
  ⟨fun a => ¬ p.accepts a, fun s => !p.run s, polyNotB p.poly,
    fun h => by rw [Bool.not_eq_true', ← Bool.not_eq_true, p.spec h]⟩

private def Check.implies (p q : Check A) : Check A :=
  { (p.not.or q) with
    accepts := fun a => p.accepts a → q.accepts a
    spec := by
      classical
      intro s a h
      rw [(p.not.or q).spec h]
      change (¬ p.accepts a ∨ q.accepts a) ↔ (p.accepts a → q.accepts a)
      tauto }

private def Check.iff (p q : Check A) : Check A :=
  ⟨fun a => p.accepts a ↔ q.accepts a, fun s => p.run s == q.run s,
    IsPolyTime.combine (fun a b : Bool => a == b) p.poly q.poly,
    fun h => by rw [beq_iff_eq, Bool.eq_iff_iff, p.spec h, q.spec h]⟩

private def Check.eq (r t : Reader A ℕ) : Check A :=
  ⟨fun a => r.get a = t.get a, fun s => decide (decodeNat (r.run s) = decodeNat (t.run s)),
    polyNatEq r.poly t.poly,
    fun h => by simp only [decide_eq_true_eq, Option.some.inj (r.decode h),
      Option.some.inj (t.decode h)]⟩

private def Check.lt (r t : Reader A ℕ) : Check A :=
  ⟨fun a => r.get a < t.get a, fun s => decide (decodeNat (r.run s) < decodeNat (t.run s)),
    polyNatLt r.poly t.poly,
    fun h => by simp only [decide_eq_true_eq, Option.some.inj (r.decode h),
      Option.some.inj (t.decode h)]⟩

private def Check.all (r : Reader A (List B)) (p : Check (A × B)) : Check A where
  accepts a := ∀ b ∈ r.get a, p.accepts (a, b)
  run s := allF (fun a b => p.run (delimit a ++ b)) s (r.run s)
  poly := polyAllF ((polyPack polyFirstFrame polyAfterFrame).comp p.poly)
    (Reader.input (A := Bits)).poly r.poly
  spec := by
    intro s a h
    rw [allF_decode (r.decode h) (Q := fun b => p.run (bitEncode (a, b))) (fun b v hv => by
      have hab : bitDecode (delimit s ++ b) = some (a, v) := by
        simp [decode_packed, h, hv]
      exact Bool.eq_iff_iff.mpr ((p.spec hab).trans (p.spec (bitDecode_bitEncode _)).symm))]
    simp only [List.all_eq_true, p.spec (bitDecode_bitEncode _)]

private def Check.any (r : Reader A (List B)) (p : Check (A × B)) : Check A where
  accepts a := ∃ b ∈ r.get a, p.accepts (a, b)
  run s := anyF (fun a b => p.run (delimit a ++ b)) s (r.run s)
  poly := polyAnyF ((polyPack polyFirstFrame polyAfterFrame).comp p.poly)
    (Reader.input (A := Bits)).poly r.poly
  spec := by
    intro s a h
    rw [anyF_decode (r.decode h) (Q := fun b => p.run (bitEncode (a, b))) (fun b v hv => by
      have hab : bitDecode (delimit s ++ b) = some (a, v) := by
        simp [decode_packed, h, hv]
      exact Bool.eq_iff_iff.mpr ((p.spec hab).trans (p.spec (bitDecode_bitEncode _)).symm))]
    simp only [List.any_eq_true, p.spec (bitDecode_bitEncode _)]

private def Check.member (vs : Reader A (List ℕ)) (v : Reader A ℕ) : Check A :=
  { Check.any vs (Check.eq v.lift Reader.input.right) with
    accepts := fun a => v.get a ∈ vs.get a
    spec := fun h => by
      rw [(Check.any vs (Check.eq v.lift Reader.input.right)).spec h]
      change (∃ b ∈ vs.get _, v.get _ = b) ↔ v.get _ ∈ vs.get _
      exact ⟨fun ⟨_, hm, he⟩ => he.symm ▸ hm, fun hm => ⟨_, hm, rfl⟩⟩ }

private def Check.count (d : Reader A ℕ) (xs : Reader A (List B)) : Check A :=
  ⟨fun a => (xs.get a).length = d.get a, fun s => frameCountEq (d.run s) (xs.run s),
    polyFrameCountEq d.poly xs.poly, fun h => by
      rw [frameCountEq_decode (xs.decode h), decide_eq_true_eq]
      rw [show decodeNat (d.run _) = d.get _ from Option.some.inj (d.decode h)]⟩

private def canonicalVertices : Bits → Bits :=
  blocks [] (fun b => [true, b]) (fun b => if b = some false then [true, true, false] else [false])

private theorem canonicalVertices_eq {s : Bits} {vs : List ℕ} (h : bitDecode s = some vs) :
    canonicalVertices s = bitEncode vs := by
  rw [decode_list_nat] at h
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hp, encode_decoded_nat_blocks]
  clear h hp
  induction ps with
  | nil => simp [canonicalVertices]
  | cons p ps ih =>
    have delimit_eq (b : Bits) : delimit b = b.flatMap (fun v => [true, v]) ++ [false] := by
      induction b with
      | nil => rfl
      | cons v b ih => simp [delimit, ih]
    simp only [List.map_cons, List.flatten_cons, canonicalVertices] at ih ⊢
    rw [blocks_frame, ih, Cslib.Complexity.FramedCNF.normalizeNat, delimit_eq]
    split <;> simp [List.flatMap_append, List.append_assoc]

private def Check.nodup (xs : Reader A (List ℕ)) : Check A where
  accepts a := (xs.get a).Nodup
  run s := FrameCount.countCheck false (canonicalVertices (xs.run s)) [true, true]
  poly := (polyPair (xs.poly.comp (polyBlocks _ _ _ : IsPolyTime canonicalVertices))
    (polyConst _)).comp (FrameCount.isPolyTime_countCheck false)
  spec := by
    intro s a h
    rw [canonicalVertices_eq (xs.decode h)]
    let ns := xs.get a
    change FrameCount.countCheck false (bitEncode ns) [true, true] = true ↔ ns.Nodup
    have encodeInj : Function.Injective (bitEncode (α := ℕ)) :=
      fun _ _ e => Option.some.inj ((bitDecode_bitEncode _).symm.trans
        ((congrArg (bitDecode (α := ℕ)) e).trans (bitDecode_bitEncode _)))
    have hblocks : undelimitBlocks (bitEncode ns) = some (ns.map bitEncode) :=
      undelimitBlocks_flatten_delimit _
    simp only [FrameCount.countCheck, hblocks, List.all_eq_true, beq_iff_eq,
      decide_eq_false_iff_not, List.length_cons, List.length_nil]
    rw [List.nodup_iff_count_eq_one]
    constructor
    · intro h v hv
      have hn := h _ (List.mem_map_of_mem hv)
      rw [List.count_map_of_injective _ _ encodeInj] at hn
      have := List.count_pos_iff.mpr hv
      omega
    · intro h b hb
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
      rw [List.count_map_of_injective _ _ encodeInj, h v hv]
      decide

private def Check.colored (i : Reader A DominatingSetInstance) (colors : Reader A (List Edge)) :
    Check A :=
  let j := i.left.pair (i.right.left.pair (Reader.constant (2 : ℕ)))
  ⟨fun a => GraphColoring.Verification.ok (i.get a).1 2 (i.get a).2.1 (colors.get a) = true,
    fun s => GraphColoring.Verification.gcCheck (j.run s) (colors.run s),
    (polyPair j.poly colors.poly).comp GraphColoring.Verification.isPolyTime_gcCheck,
    fun h => by
      simp only [GraphColoring.Verification.gcCheck, j.decode h, colors.decode h]
      rfl⟩

private def edgeBetween (es : List Edge) (a b : ℕ) : Prop :=
  (a, b) ∈ es ∨ (b, a) ∈ es

private def Check.edge (es : Reader A (List Edge)) (x y : Reader A ℕ) : Check A :=
  let t : Reader (A × Edge) Edge := Reader.input.right
  { Check.any es (((Check.eq x.lift t.left).and (Check.eq y.lift t.right)).or
      ((Check.eq y.lift t.left).and (Check.eq x.lift t.right))) with
    accepts := fun a => edgeBetween (es.get a) (x.get a) (y.get a)
    spec := fun h => by
      rw [Check.spec _ h]
      change (∃ p ∈ es.get _, (x.get _ = p.1 ∧ y.get _ = p.2) ∨
        (y.get _ = p.1 ∧ x.get _ = p.2)) ↔ _
      simp only [edgeBetween]
      constructor
      · rintro ⟨⟨u, v⟩, hp, hh | hh⟩
        · exact Or.inl (by simpa [hh.1, hh.2] using hp)
        · exact Or.inr (by simpa [hh.1, hh.2] using hp)
      · intro hp
        rcases hp with hp | hp
        · exact ⟨_, hp, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨_, hp, Or.inr ⟨rfl, rfl⟩⟩ }

private def Check.allowed (es : Reader A (List Edge)) (x y z v : Reader A ℕ) : Check A :=
  (Check.eq v x).or ((Check.eq v z).or
    ((Check.eq v y).not.and ((Check.edge es y v).not.and
      ((Check.edge es x v).and (Check.edge es z v)).not)))

private def Check.closedCut (es : Reader A (List Edge)) (x y z : Reader A ℕ)
    (side : Reader A (List ℕ)) : Check A :=
  let e : Reader (A × Edge) Edge := Reader.input.right
  ((Check.member side x).and (Check.member side z).not).and
    (Check.all es
      (((Check.allowed es.lift x.lift y.lift z.lift e.left).and
        (Check.allowed es.lift x.lift y.lift z.lift e.right)).implies
        ((Check.member side.lift e.left).iff (Check.member side.lift e.right))))

private def Check.hasCut (es : Reader A (List Edge)) (cuts : Reader A (List Cut))
    (x y z : Reader A ℕ) : Check A :=
  let cut : Reader (A × Cut) Cut := Reader.input.right
  ((((Check.edge es x y).and (Check.edge es y z)).and (Check.eq x z).not).implies
    (Check.any cuts ((Check.eq x.lift cut.left).and ((Check.eq y.lift cut.right.left).and
      ((Check.eq z.lift cut.right.right.left).and
        (Check.closedCut es.lift x.lift y.lift z.lift cut.right.right.right))))))

-- All vertices that can take part in a two-edge path appear as endpoints.
private def Check.everyEndpoint (es : Reader A (List Edge)) (p : Check (A × ℕ)) : Check A :=
  let e : Reader (A × Edge) Edge := Reader.input.right
  let read (r : Reader (A × Edge) ℕ) := (Reader.input.left : Reader (A × Edge) A).pair r
  let atEnd (r : Reader (A × Edge) ℕ) : Check (A × Edge) :=
    ⟨fun a => p.accepts ((read r).get a), p.run ∘ (read r).run, (read r).poly.comp p.poly,
      fun h => p.spec ((read r).decode h)⟩
  Check.all es ((atEnd e.left).and (atEnd e.right))

private def Check.chordal (es : Reader A (List Edge)) (cuts : Reader A (List Cut)) : Check A :=
  let vertex {D : Type} [BitstringEncoding D] : Reader (D × ℕ) ℕ := Reader.input.right
  Check.everyEndpoint es (Check.everyEndpoint es.lift (Check.everyEndpoint es.lift.lift
    (Check.hasCut es.lift.lift.lift cuts.lift.lift.lift vertex.lift.lift vertex.lift vertex)))

private def Check.dominates (es : Reader A (List Edge)) (n : Reader A ℕ)
    (omits : Reader A (List ℕ)) : Check A :=
  let v : Reader (A × ℕ) ℕ := Reader.input.right
  let e : Reader ((A × ℕ) × Edge) Edge := Reader.input.right
  let neighbor (u w : Reader ((A × ℕ) × Edge) ℕ) :=
    (Check.eq w v.lift).and (Check.member omits.lift.lift u).not
  Check.all omits ((Check.lt v n.lift).and
    (Check.any es.lift ((neighbor e.left e.right).or (neighbor e.right e.left))))

private abbrev Data := DominatingSetInstance × Certificate

private def certificateCheck : Check Data :=
  let i : Reader Data DominatingSetInstance := Reader.input.left
  let c : Reader Data Certificate := Reader.input.right
  let es := i.right.left
  let omits := c.right.left
  let d := c.right.right.left
  let k := i.right.right
  (Check.colored i c.left).and
    ((Check.lt (Reader.constant 0) k).and
      ((Check.count d omits).and
        ((Check.lt (k.plus d) i.left).not.and
          ((Check.nodup omits).and
            ((Check.dominates es i.left omits).and
              (Check.chordal es c.right.right.right))))))

private def verify (q : Bits × Bits) : Bool :=
  let s := delimit q.1 ++ q.2
  (bitDecode (α := Data) s).isSome && certificateCheck.run s

private theorem polyVerify : IsPolyTime verify := by
  have edge : PolyDecodable Edge := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have nat := polyDecodable_nat
  have es := polyDecodable_list edge
  have ns := polyDecodable_list nat
  have cut := polyDecodable_prod nat (polyDecodable_prod nat (polyDecodable_prod nat ns))
  have valid : PolyDecodable Data :=
    polyDecodable_prod (polyDecodable_prod nat (polyDecodable_prod es nat))
      (polyDecodable_prod es (polyDecodable_prod ns (polyDecodable_prod nat
        (polyDecodable_list cut))))
  have raw : IsPolyTime fun s => (bitDecode (α := Data) s).isSome && certificateCheck.run s :=
    IsPolyTime.combine Bool.and (valid id (Reader.input (A := Data)).poly) certificateCheck.poly
  have unpack : IsPolyTime fun s => delimit (unframeBits (firstFrame s)) ++
      unframeBits (afterFrame s) :=
    polyPack (polyFirstFrame.comp (polyBlocks _ _ _)) (polyAfterFrame.comp (polyBlocks _ _ _))
  apply polyFromRaw (unpack.comp raw)
  rintro ⟨x, w⟩
  have hp : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp [Function.comp_apply, verify, hp, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]


private def endpoints (es : List Edge) : List ℕ :=
  es.flatMap fun e => [e.1, e.2]

private theorem endpoint_iff {es : List Edge} {v : ℕ} :
    v ∈ endpoints es ↔ ∃ e ∈ es, v = e.1 ∨ v = e.2 := by
  simp [endpoints]

private theorem left_endpoint {es : List Edge} {e : Edge} (h : e ∈ es) :
    e.1 ∈ endpoints es := endpoint_iff.mpr ⟨e, h, Or.inl rfl⟩

private theorem right_endpoint {es : List Edge} {e : Edge} (h : e ∈ es) :
    e.2 ∈ endpoints es := endpoint_iff.mpr ⟨e, h, Or.inr rfl⟩

private theorem everyEndpoint_spec (es : Reader A (List Edge)) (p : Check (A × ℕ)) (a : A) :
    (Check.everyEndpoint es p).accepts a ↔ ∀ v ∈ endpoints (es.get a), p.accepts (a, v) := by
  change (∀ e ∈ es.get a, p.accepts (a, e.1) ∧ p.accepts (a, e.2)) ↔ _
  constructor
  · intro h v hv
    obtain ⟨e, he, rfl | rfl⟩ := endpoint_iff.mp hv
    · exact (h e he).1
    · exact (h e he).2
  · exact fun h e he => ⟨h _ (left_endpoint he), h _ (right_endpoint he)⟩

private def allowedNum (es : List Edge) (x y z v : ℕ) : Prop :=
  v = x ∨ v = z ∨ v ≠ y ∧ ¬ edgeBetween es y v ∧ ¬ (edgeBetween es x v ∧ edgeBetween es z v)

private def cutOK (es : List Edge) (x y z : ℕ) (side : List ℕ) : Prop :=
  (x ∈ side ∧ z ∉ side) ∧ ∀ e ∈ es,
    allowedNum es x y z e.1 ∧ allowedNum es x y z e.2 → (e.1 ∈ side ↔ e.2 ∈ side)

private def coversPaths (es : List Edge) (cuts : List Cut) : Prop :=
  ∀ x ∈ endpoints es, ∀ y ∈ endpoints es, ∀ z ∈ endpoints es,
    (edgeBetween es x y ∧ edgeBetween es y z) ∧ x ≠ z →
      ∃ t ∈ cuts, x = t.1 ∧ y = t.2.1 ∧ z = t.2.2.1 ∧ cutOK es x y z t.2.2.2

private theorem chordal_spec (es : Reader A (List Edge)) (cuts : Reader A (List Cut)) (a : A) :
    (Check.chordal es cuts).accepts a ↔ coversPaths (es.get a) (cuts.get a) := by
  simp only [Check.chordal, everyEndpoint_spec]
  rfl

private def domOK (i : DominatingSetInstance) (omits : List ℕ) : Prop :=
  ∀ v ∈ omits, v < i.1 ∧ ∃ e ∈ i.2.1, (e.2 = v ∧ e.1 ∉ omits) ∨ (e.1 = v ∧ e.2 ∉ omits)

private theorem certificate_spec (i : DominatingSetInstance) (w : Certificate) :
    certificateCheck.accepts (i, w) ↔
      GraphColoring.Verification.ok i.1 2 i.2.1 w.1 = true ∧
      0 < i.2.2 ∧ w.2.1.length = w.2.2.1 ∧ i.1 ≤ i.2.2 + w.2.2.1 ∧
      w.2.1.Nodup ∧ domOK i w.2.1 ∧ coversPaths i.2.1 w.2.2.2 := by
  change (_ ∧ _ ∧ _ ∧ ¬ (i.2.2 + w.2.2.1 < i.1) ∧ _ ∧ domOK i w.2.1 ∧
    (Check.chordal _ _).accepts (i, w)) ↔ _
  rw [chordal_spec, not_lt]
  rfl

private theorem adj_iff {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i)
    (u v : Fin i.1) : (Graph i).Adj u v ↔ edgeBetween i.2.1 u.val v.val := by
  change (u ≠ v ∧ edgeBetween i.2.1 u.val v.val) ↔ _
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  exact h.elim (fun h => (hw.2 _ h).2.2.1 rfl) (fun h => (hw.2 _ h).2.2.1 rfl)

private theorem allowed_iff {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i)
    (x y z v : Fin i.1) :
    allowed (Graph i) x y z v ↔ allowedNum i.2.1 x.val y.val z.val v.val := by
  simp only [allowed, allowedNum, ne_eq, Fin.ext_iff, adj_iff hw]

private theorem adj_endpoint {i : DominatingSetInstance} {u v : Fin i.1}
    (h : (Graph i).Adj u v) : u.val ∈ endpoints i.2.1 := by
  rcases h.2 with h | h
  · exact left_endpoint h
  · exact right_endpoint h

private theorem bounds_of_endpoint {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i)
    {v : ℕ} (hv : v ∈ endpoints i.2.1) : v < i.1 := by
  obtain ⟨e, he, hv | hv⟩ := endpoint_iff.mp hv
  · exact hv ▸ (hw.2 e he).1
  · exact hv ▸ (hw.2 e he).2.1

private theorem cut_disconnected {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i)
    {x y z : Fin i.1} {side : List ℕ} (hc : cutOK i.2.1 x.val y.val z.val side) :
    ¬ (remaining (Graph i) x y z).Reachable x z := by
  have same {u v : Fin i.1} (h : (remaining (Graph i) x y z).Adj u v) :
      u.val ∈ side ↔ v.val ∈ side := by
    have hu := (allowed_iff hw x y z u).mp h.2.1
    have hv := (allowed_iff hw x y z v).mp h.2.2
    rcases h.1.2 with he | he
    · exact hc.2 _ he ⟨hu, hv⟩
    · exact (hc.2 _ he ⟨hv, hu⟩).symm
  have invariant {u v : Fin i.1} (p : (remaining (Graph i) x y z).Walk u v) :
      u.val ∈ side ↔ v.val ∈ side := by
    induction p with
    | nil => rfl
    | cons e _ ih => exact (same e).trans ih
  rintro ⟨p⟩
  exact hc.1.2 ((invariant p).mp hc.1.1)

private theorem chordality_of_cuts {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i)
    (c : (Graph i).Coloring (Fin 2)) {cuts : List Cut} (hc : coversPaths i.2.1 cuts) :
    ∀ k, 6 ≤ k → ¬ (cycleGraph k).IsIndContained (Graph i) := by
  apply (no_cycle_iff_separated c).mpr
  intro x y z hxy hyz hxz
  obtain ⟨t, _, _, _, _, hcut⟩ := hc _ (adj_endpoint hxy) _ (adj_endpoint hyz) _
    (adj_endpoint hyz.symm)
    ⟨⟨(adj_iff hw _ _).mp hxy, (adj_iff hw _ _).mp hyz⟩, fun e => hxz (Fin.ext e)⟩
  exact cut_disconnected hw hcut

private theorem feasible_of_omissions {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i)
    {D : List ℕ} (hd : domOK i D) (hnd : D.Nodup) (hk : i.1 ≤ i.2.2 + D.length) :
    DominatingSetFeasible i := by
  let S : Finset (Fin i.1) := Finset.univ.filter fun v => v.val ∉ D
  have memS (v : Fin i.1) : v ∈ S ↔ v.val ∉ D := by simp [S]
  have image : Sᶜ.image Fin.val = D.toFinset := by
    ext v
    simp only [Finset.mem_image, Finset.mem_compl, memS, not_not, List.mem_toFinset]
    exact ⟨fun ⟨u, hu, he⟩ => he ▸ hu, fun hv => ⟨⟨v, (hd v hv).1⟩, hv, rfl⟩⟩
  have hcard : Sᶜ.card = D.length := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective, image,
      List.toFinset_card_of_nodup hnd]
  have hsum := S.card_compl_add_card
  rw [Fintype.card_fin, hcard] at hsum
  refine ⟨S, by omega, fun v => ?_⟩
  by_cases hv : v.val ∈ D
  · right
    obtain ⟨e, he, h | h⟩ := (hd _ hv).2
    · exact ⟨⟨e.1, (hw.2 _ he).1⟩, (memS _).mpr h.2,
        (adj_iff hw _ _).2 (Or.inl (h.1 ▸ he))⟩
    · exact ⟨⟨e.2, (hw.2 _ he).2.1⟩, (memS _).mpr h.2,
        (adj_iff hw _ _).2 (Or.inr (h.1 ▸ he))⟩
  · exact Or.inl ((memS _).mpr hv)

private theorem certificate_sound {i : DominatingSetInstance} {w : Certificate}
    (h : certificateCheck.accepts (i, w)) : WellFormed i ∧ DominatingSetFeasible i := by
  obtain ⟨hcol, hp, hl, hk, hnd, hd, hch⟩ := (certificate_spec i w).1 h
  obtain ⟨hw, ⟨c⟩⟩ := GraphColoring.Verification.sound hcol
  exact ⟨⟨hw, ⟨c⟩, chordality_of_cuts hw c hch, hp⟩,
    feasible_of_omissions hw hd hnd (hl ▸ hk)⟩

private def activeVertices (i : DominatingSetInstance) : Finset (Fin i.1) :=
  Finset.univ.filter fun v => v.val ∈ endpoints i.2.1

private theorem mem_activeVertices {i : DominatingSetInstance} (v : Fin i.1) :
    v ∈ activeVertices i ↔ v.val ∈ endpoints i.2.1 := by
  simp [activeVertices]

private theorem active_card (i : DominatingSetInstance) :
    (activeVertices i).card ≤ 2 * i.2.1.length := by
  have sub : (activeVertices i).image Fin.val ⊆ (endpoints i.2.1).toFinset := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    exact List.mem_toFinset.mpr ((mem_activeVertices v).mp hv)
  have le := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ Fin.val_injective] at le
  simpa [endpoints, List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm] using le

private noncomputable def omissions {i : DominatingSetInstance} (S : Finset (Fin i.1)) : List ℕ :=
  Sᶜ.toList.map Fin.val

private theorem mem_omissions {i : DominatingSetInstance} (S : Finset (Fin i.1)) (v : Fin i.1) :
    v.val ∈ omissions S ↔ v ∉ S := by
  simp [omissions, Fin.val_injective.eq_iff]

private theorem omissions_ok {i : DominatingSetInstance} {S : Finset (Fin i.1)}
    (hd : ∀ v : Fin i.1, v ∈ S ∨ ∃ u ∈ S, (Graph i).Adj u v) :
    domOK i (omissions S) ∧ Sᶜ ⊆ activeVertices i := by
  constructor
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨u, hu, ha⟩ := (hd w).resolve_left (by simpa using hw)
    refine ⟨w.isLt, ?_⟩
    have hkeep : u.val ∉ omissions S := fun hh => (mem_omissions S u).mp hh hu
    rcases ha.2 with he | he
    · exact ⟨_, he, Or.inl ⟨rfl, hkeep⟩⟩
    · exact ⟨_, he, Or.inr ⟨rfl, hkeep⟩⟩
  · intro v hv
    obtain ⟨u, _, ha⟩ := (hd v).resolve_left (Finset.mem_compl.mp hv)
    exact (mem_activeVertices v).mpr (adj_endpoint ha.symm)

private noncomputable def sideOf (i : DominatingSetInstance) (x y z : Fin i.1) : List ℕ :=
  open Classical in
  (((activeVertices i).filter ((remaining (Graph i) x y z).Reachable x)).toList.map Fin.val)

private theorem mem_sideOf {i : DominatingSetInstance} (x y z v : Fin i.1)
    (hv : v.val ∈ endpoints i.2.1) :
    v.val ∈ sideOf i x y z ↔ (remaining (Graph i) x y z).Reachable x v := by
  classical
  simp [sideOf, Fin.val_injective.eq_iff, mem_activeVertices, hv]

private theorem sideOf_ok {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i)
    {x y z : Fin i.1} (hxy : (Graph i).Adj x y) (hyz : (Graph i).Adj y z)
    (hn : ¬ (remaining (Graph i) x y z).Reachable x z) :
    cutOK i.2.1 x.val y.val z.val (sideOf i x y z) := by
  refine ⟨⟨(mem_sideOf x y z x (adj_endpoint hxy)).mpr Reachable.rfl,
    fun h => hn ((mem_sideOf x y z z (adj_endpoint hyz.symm)).mp h)⟩, ?_⟩
  intro e he ha
  let u : Fin i.1 := ⟨e.1, (hw.2 e he).1⟩
  let v : Fin i.1 := ⟨e.2, (hw.2 e he).2.1⟩
  have adj : (remaining (Graph i) x y z).Adj u v :=
    ⟨(adj_iff hw u v).mpr (Or.inl he), (allowed_iff hw x y z u).mpr ha.1,
      (allowed_iff hw x y z v).mpr ha.2⟩
  rw [mem_sideOf x y z u (left_endpoint he), mem_sideOf x y z v (right_endpoint he)]
  exact ⟨fun h => h.trans adj.reachable, fun h => h.trans adj.symm.reachable⟩

private noncomputable def cutsFor (i : DominatingSetInstance) : List Cut :=
  let vs := (activeVertices i).toList
  vs.flatMap fun x => vs.flatMap fun y => vs.map fun z =>
    (x.val, y.val, z.val, sideOf i x y z)

private theorem cutsFor_ok {i : DominatingSetInstance}
    (hw : DominatingSet.WellFormed i) (c : (Graph i).Coloring (Fin 2))
    (hch : ∀ k, 6 ≤ k → ¬ (cycleGraph k).IsIndContained (Graph i)) :
    coversPaths i.2.1 (cutsFor i) := by
  intro a ha b hb d hd ⟨⟨hab, hbd⟩, had⟩
  let x : Fin i.1 := ⟨a, bounds_of_endpoint hw ha⟩
  let y : Fin i.1 := ⟨b, bounds_of_endpoint hw hb⟩
  let z : Fin i.1 := ⟨d, bounds_of_endpoint hw hd⟩
  have hxy := (adj_iff hw x y).mpr hab
  have hyz := (adj_iff hw y z).mpr hbd
  have hn := (no_cycle_iff_separated c).mp hch x y z hxy hyz (fun h => had (congrArg Fin.val h))
  refine ⟨(a, b, d, sideOf i x y z), ?_, rfl, rfl, rfl, sideOf_ok hw hxy hyz hn⟩
  unfold cutsFor
  exact List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr ((mem_activeVertices x).mpr ha),
    List.mem_flatMap.mpr ⟨y, Finset.mem_toList.mpr ((mem_activeVertices y).mpr hb),
      List.mem_map.mpr ⟨z, Finset.mem_toList.mpr ((mem_activeVertices z).mpr hd), rfl⟩⟩⟩

private theorem pair_length {B C : Type} [BitstringEncoding B] [BitstringEncoding C]
    (b : B) (c : C) : (bitEncode (b, c)).length =
      2 * (bitEncode b).length + 1 + (bitEncode c).length := by
  change (delimit (bitEncode b) ++ bitEncode c).length = _
  rw [List.length_append, length_delimit]

private theorem list_length_bound {B : Type} [BitstringEncoding B]
    (xs : List B) (k : ℕ) (h : ∀ x ∈ xs, (bitEncode x).length ≤ k) :
    (bitEncode xs).length ≤ xs.length * (2 * k + 1) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    change (delimit (bitEncode x) ++ bitEncode xs).length ≤ (xs.length + 1) * (2 * k + 1)
    rw [List.length_append, length_delimit, Nat.add_mul]
    have h₁ := h x List.mem_cons_self
    have h₂ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

private theorem flatMap_length_bound {B C : Type} (xs : List B) (f : B → List C)
    (k : ℕ) (h : ∀ x ∈ xs, (f x).length ≤ k) :
    (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    simpa only [Nat.add_comm k] using
      Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem cutLengths (i : DominatingSetInstance) (L : ℕ) (hL : 1 ≤ L)
    (hv : (activeVertices i).card ≤ 2 * L) (hn : i.1.size ≤ L) :
    (bitEncode (cutsFor i)).length ≤ 248 * L ^ 5 := by
  let vs := (activeVertices i).toList
  have len (x y z : Fin i.1) : (sideOf i x y z).length ≤ 2 * L := by
    classical
    simp only [sideOf, List.length_map, Finset.length_toList]
    exact Finset.card_filter_le _ _ |>.trans hv
  have bits (v : Fin i.1) : v.val.size ≤ L := (Nat.size_le_size v.isLt.le).trans hn
  have sideBits (x y z : Fin i.1) : (bitEncode (sideOf i x y z)).length ≤ 6 * L ^ 2 := by
    have h := list_nat_encode_length_le (sideOf i x y z) L fun w hw => by
      unfold sideOf at hw
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
      exact bits v
    refine h.trans ((Nat.mul_le_mul_right _ (len x y z)).trans ?_)
    nlinarith
  have oneCut (x y z : Fin i.1) :
      (bitEncode (x.val, y.val, z.val, sideOf i x y z)).length ≤ 15 * L ^ 2 := by
    rw [pair_length, pair_length, pair_length]
    simp only [BinaryNatEncoding.length_bitEncode]
    nlinarith [bits x, bits y, bits z, sideBits x y z, Nat.le_mul_self L]
  have hl : vs.length ≤ 2 * L := by simpa [vs]
  have num : (cutsFor i).length ≤ (2 * L) ^ 3 := by
    unfold cutsFor
    calc
      _ ≤ vs.length * (2 * L * (2 * L)) := by
        apply flatMap_length_bound
        intro x _
        refine (flatMap_length_bound vs _ (2 * L) (fun y _ => ?_)).trans
          (Nat.mul_le_mul_right _ hl)
        simpa only [List.length_map] using hl
      _ ≤ (2 * L) * (2 * L * (2 * L)) := Nat.mul_le_mul_right _ hl
      _ = (2 * L) ^ 3 := by ring
  have hc : ∀ t ∈ cutsFor i, (bitEncode t).length ≤ 15 * L ^ 2 := by
    intro t ht
    unfold cutsFor at ht
    obtain ⟨x, _, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨y, _, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp ht
    exact oneCut x y z
  refine (list_length_bound _ _ hc).trans ((Nat.mul_le_mul_right _ num).trans ?_)
  calc
    (2 * L) ^ 3 * (2 * (15 * L ^ 2) + 1) ≤ (2 * L) ^ 3 * (31 * L ^ 2) := by
      apply Nat.mul_le_mul_left
      nlinarith [Nat.le_mul_self L]
    _ = 248 * L ^ 5 := by ring

private noncomputable def witnessBound : Polynomial ℕ := Polynomial.C 512 * (Polynomial.X + 1)^5

private theorem certificate_complete {x : Bits} {i : DominatingSetInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : DominatingSetFeasible i) :
    ∃ w : Certificate, (bitEncode w).length ≤ witnessBound.eval x.length ∧
      certificateCheck.accepts (i, w) := by
  obtain ⟨S, hS, hdom⟩ := hf
  obtain ⟨hformat, ⟨c⟩, hch, hp⟩ := hw
  obtain ⟨cs, hcs, hcl, hvalues⟩ :=
    GraphColoring.Verification.complete (n := i.1) (K := 2) hformat ⟨c⟩
  let D := omissions S
  let L := x.length + 1
  have hL : 1 ≤ L := by omega
  have hE : i.2.1.length ≤ L := by
    have h := decoded_middle_list_length_le (show bitDecode x = some (i.1, i.2.1, i.2.2) from hx)
    omega
  have hA : (activeVertices i).card ≤ 2 * L := (active_card i).trans (Nat.mul_le_mul_left 2 hE)
  have hbits : i.1.size ≤ L := by
    have hh := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
    have hn : decodeNat (firstFrame x) = i.1 := Option.some.inj (decode_pair_fields hx).1
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hn,
      BinaryNatEncoding.length_encodeNat] at hh
    have := length_frames x
    omega
  have hdl : D.length = Sᶜ.card := by simp [D, omissions]
  obtain ⟨hD, hsub⟩ := omissions_ok hdom
  have hDlen : D.length ≤ 2 * L := by
    rw [hdl]
    exact (Finset.card_le_card hsub).trans hA
  refine ⟨(cs, D, D.length, cutsFor i), ?_, (certificate_spec _ _).mpr ?_⟩
  · have hcols : (bitEncode cs).length ≤ 15 * L ^ 2 := by
      have h := GraphColoring.Verification.witness_length_le _ _ hvalues
      rw [hcl] at h
      have hb : 6 * (2 * i.2.1.length) + 3 ≤ 15 * L := by omega
      refine h.trans ((Nat.mul_le_mul hE hb).trans ?_)
      ring_nf
      rfl
    have hverts : (bitEncode D).length ≤ 6 * L ^ 2 := by
      have hh := list_nat_encode_length_le D L (fun v hv =>
        (Nat.size_le_size (hD v hv).1.le).trans hbits)
      exact hh.trans ((Nat.mul_le_mul_right _ hDlen).trans (by nlinarith))
    have hcount : (bitEncode D.length).length ≤ 2 * L := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans hDlen
    have hcuts := cutLengths i L hL hA hbits
    have hmono : L ^ 2 ≤ L ^ 5 := Nat.pow_le_pow_right hL (by decide)
    have hlin : L ≤ L ^ 5 := by simpa using Nat.pow_le_pow_right hL (show 1 ≤ 5 by decide)
    rw [pair_length, pair_length, pair_length]
    simp only [witnessBound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    change _ ≤ 512 * L ^ 5
    omega
  · have hc := S.card_compl_add_card
    rw [Fintype.card_fin, ← hdl] at hc
    have hk : i.1 ≤ i.2.2 + D.length := by omega
    exact ⟨hcs, hp, rfl, hk,
      List.Nodup.map Fin.val_injective (Finset.nodup_toList _), hD, cutsFor_ok hformat c hch⟩

/-- **DOMINATING SET on chordal bipartite graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem dominatingSetChordalBipartite_mem_NP :
    dominatingSetChordalBipartiteDec ∈ Cslib.Complexity.NP := by
  refine ⟨witnessBound, verify, polyVerify, fun x => ?_⟩
  simp only [dominatingSetChordalBipartiteDec]
  cases hx : bitDecode (α := DominatingSetInstance) x with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro w _
    unfold verify
    simp [decode_packed, hx]
  | some i =>
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hsize, hc⟩ := certificate_complete hx hw hf
      have hd : bitDecode (α := Data) (delimit x ++ bitEncode w) = some (i, w) := by
        simp [decode_packed, hx, bitDecode_bitEncode]
      exact ⟨bitEncode w, hsize, by simpa [verify, hd] using (certificateCheck.spec hd).mpr hc⟩
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none =>
        simp [verify, decode_packed, hx, hw] at hv
      | some c =>
        have hd : bitDecode (α := Data) (delimit x ++ w) = some (i, c) := by
          simp [decode_packed, hx, hw]
        exact certificate_sound ((certificateCheck.spec hd).mp (by simpa [verify, hd] using hv))

end MetaMathlibExt.Complexity.NPComplete.DominatingSetChordalBipartite
