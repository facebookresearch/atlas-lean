/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesK4FreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# PARTITION INTO CLIQUES on K₄-free graphs belongs to NP

The vertex count `n` is binary, so even listing all isolated vertices can cost too much. Instead
of giving every vertex a block number, the certificate lists `n - K` edges `(v, r)` directing
vertices to representatives of their blocks. Every vertex not on the left represents itself.
Two left endpoints with the same representative must be adjacent. Conversely, from a partition
into at most `K` cliques we may leave extra vertices as singleton blocks to reach exactly `K`.

The verifier checks both edge lists with the GRAPH COLORING verifier, using vertex names as
colors. It detects a four-clique by testing pairs of input edges for all four cross edges.
Neither check enumerates the vertex set.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesK4Free

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open PartitionIntoCliques (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumWeightConnectedSubgraph (polyNatAdd size_decodeNat_le)

private abbrev Edges := List (ℕ × ℕ)

private def Joined (E : Edges) (a b : ℕ) : Prop := (a, b) ∈ E ∨ (b, a) ∈ E

private def Cross (E : Edges) (e f : ℕ × ℕ) : Prop :=
  Joined E e.1 f.1 ∧ Joined E e.1 f.2 ∧ Joined E e.2 f.1 ∧ Joined E e.2 f.2

private def Compatible (E : Edges) (e f : ℕ × ℕ) : Prop :=
  Joined E e.1 e.2 ∧ e.1 ≠ f.2 ∧ (e.1 = f.1 → e.2 = f.2) ∧
    (e.2 = f.2 → e.1 = f.1 ∨ Joined E e.1 f.1)

variable {n K : ℕ} {E R : Edges}

-- The identity coloring needs no certificate beyond the edge list itself.
private theorem identity_ok (h : GraphColoring.WellFormed (n, E, n)) :
    GraphColoring.Verification.ok n n E E = true := by
  open GraphColoring.Verification in
    have hr : recs E E = E.map (fun e => (e.1, e.2, e.1, e.2)) := by
      simpa using recs_map E id
    simp only [ok, hr, Bool.and_eq_true, beq_self_eq_true, true_and, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne, List.all_map, List.all_eq_true, Function.comp_apply,
      single_iff, allPairs_iff, List.pairwise_map]
    refine ⟨⟨eq_or_ne n 0, fun e he => ?_⟩, h.1.imp_of_mem fun {e f} he hf hne => ?_⟩
    · obtain ⟨ha, hb, hab, -⟩ := h.2 e he
      exact ⟨ha, hb, ha, hb, hab, hab⟩
    · rw [pairOk_iff]
      exact ⟨fun heq => hne (Prod.ext heq.1 heq.2),
        fun heq => (h.2 f hf).2.2.2 ((Prod.ext heq.1 heq.2 : e = (f.2, f.1)) ▸ he),
        id, id, id, id⟩

private theorem noCross_iff (hw : GraphColoring.WellFormed (n, E, n)) :
    (∀ e ∈ E, ∀ f ∈ E, ¬ Cross E e f) ↔ (Graph (n, E, K)).CliqueFree 4 := by
  constructor
  · intro h S hS
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp hS.2
    have edge (u v : Fin n) (hu : u ∈ ({a, b, c, d} : Finset (Fin n)))
        (hv : v ∈ ({a, b, c, d} : Finset (Fin n))) (hne : u ≠ v) : Joined E u v :=
      (hS.1 hu hv hne).2
    have ac := edge a c (by simp) (by simp) hac
    have ad := edge a d (by simp) (by simp) had
    have bc := edge b c (by simp) (by simp) hbc
    have bd := edge b d (by simp) (by simp) hbd
    rcases edge a b (by simp) (by simp) hab with ab | ba <;>
      rcases edge c d (by simp) (by simp) hcd with cd | dc
    · exact h _ ab _ cd ⟨ac, ad, bc, bd⟩
    · exact h _ ab _ dc ⟨ad, ac, bd, bc⟩
    · exact h _ ba _ cd ⟨bc, bd, ac, ad⟩
    · exact h _ ba _ dc ⟨bd, bc, ad, ac⟩
  · rintro h ⟨a, b⟩ hab ⟨c, d⟩ hcd ⟨hac, had, hbc, hbd⟩
    let A : Fin n := ⟨a, (hw.2 _ hab).1⟩
    let B : Fin n := ⟨b, (hw.2 _ hab).2.1⟩
    let C : Fin n := ⟨c, (hw.2 _ hcd).1⟩
    let D : Fin n := ⟨d, (hw.2 _ hcd).2.1⟩
    have adj (u v : Fin n) (huv : Joined E u v) : (Graph (n, E, K)).Adj u v := by
      refine ⟨?_, huv⟩
      rintro rfl
      exact (hw.2 _ (huv.elim id id)).2.2.1 rfl
    have ht : (Graph (n, E, K)).IsNClique 3 {B, C, D} :=
      SimpleGraph.is3Clique_triple_iff.mpr ⟨adj B C hbc, adj B D hbd, adj C D (.inl hcd)⟩
    apply h _ (ht.insert (a := A) ?_)
    simpa using And.intro (adj A B (.inl hab)) (And.intro (adj A C hac) (adj A D had))

-- The vertices not redirected by R index all blocks, including the isolated vertices.
private theorem feasible_of_links (hw : GraphColoring.WellFormed (n, R, n))
    (hlen : K + R.length = n) (hp : ∀ e ∈ R, ∀ f ∈ R, Compatible E e f) :
    PartitionIntoCliquesFeasible (n, E, K) := by
  let D := (R.map Prod.fst).toFinset
  let S := Finset.range n \ D
  have hD : D ⊆ Finset.range n := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact Finset.mem_range.mpr (hw.2 _ he).1
  have hd : (R.map Prod.fst).Nodup := hw.1.map_on fun e he f hf h =>
    Prod.ext h ((hp e he f hf).2.2.1 h)
  have hs : Fintype.card S = K := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset hD, Finset.card_range,
      List.toFinset_card_of_nodup hd, List.length_map]
    omega
  have cover (u : Fin n) : ∃ r : S, u.val = r.val ∨ (u.val, r.val) ∈ R := by
    by_cases hu : u.val ∈ D
    · obtain ⟨⟨a, b⟩, hab, ha⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
      have hb : b ∉ D := by
        intro h
        obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
        exact (hp _ he _ hab).2.1 heq
      exact ⟨⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hw.2 _ hab).2.1, hb⟩⟩,
        Or.inr ((show a = u.val from ha) ▸ hab)⟩
    · exact ⟨⟨u.val, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr u.isLt, hu⟩⟩, Or.inl rfl⟩
  choose r hr using cover
  let num := Fintype.equivFin S
  refine ⟨_, hs.le, fun u => num (r u), fun j u hu v hv hne => ⟨hne, ?_⟩⟩
  have he : r u = r v := num.injective ((show num (r u) = j from hu).trans hv.symm)
  have hu' := hr u
  rw [he] at hu'
  change Joined E u v
  rcases hu' with hu' | hu' <;> rcases hr v with hv' | hv'
  · exact (hne (Fin.ext (hu'.trans hv'.symm))).elim
  · rw [hu']
    exact (hp _ hv' _ hv').1.symm
  · rw [hv']
    exact (hp _ hu' _ hu').1
  · exact ((hp _ hu' _ hv').2.2.2 rfl).resolve_left (fun h => hne (Fin.ext h))

private theorem links_of_feasible (hK : 0 < K ∧ K ≤ n)
    (hf : PartitionIntoCliquesFeasible (n, E, K)) :
    ∃ R : Edges, GraphColoring.WellFormed (n, R, n) ∧ K + R.length = n ∧
      ∀ e ∈ R, ∀ f ∈ R, Compatible E e f := by
  obtain ⟨k, hk, c, hc⟩ := hf
  have : Nonempty (Fin n) := ⟨⟨0, hK.1.trans_le hK.2⟩⟩
  let r : Fin k → Fin n := Function.invFun c
  let S := Finset.univ.image r
  have hs : S.card ≤ K := Finset.card_image_le.trans (by simpa using hk)
  obtain ⟨D, hD, hd⟩ := Finset.le_card_iff_exists_subset_card.mp
    (show n - K ≤ Sᶜ.card by rw [Finset.card_compl, Fintype.card_fin]; omega)
  let link (u : Fin n) : ℕ × ℕ := (u.val, (r (c u)).val)
  have sep (u : Fin n) (hu : u ∈ D) (j : Fin k) : u.val ≠ (r j).val := by
    intro he
    exact Finset.mem_compl.mp (hD hu) ((Fin.ext he : u = r j).symm ▸
      Finset.mem_image_of_mem r (Finset.mem_univ j))
  have same (u : Fin n) : c (r (c u)) = c u := Function.invFun_eq ⟨u, rfl⟩
  have edge (u v : Fin n) (he : c u = c v) (hne : u ≠ v) : Joined E u v :=
    (hc (c v) he rfl hne).2
  refine ⟨D.toList.map link, ⟨D.nodup_toList.map (fun _ _ h => Fin.ext (congrArg Prod.fst h)),
    ?_⟩, ?_, ?_⟩
  · intro e he
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
    refine ⟨u.isLt, (r (c u)).isLt, sep u (Finset.mem_toList.mp hu) _, ?_⟩
    intro h
    obtain ⟨v, hv, heq⟩ := List.mem_map.mp h
    exact sep v (Finset.mem_toList.mp hv) (c u) (congrArg Prod.fst heq)
  · rw [List.length_map, Finset.length_toList, hd, Nat.add_sub_of_le hK.2]
  · intro e he f hf
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hf
    have h := sep u (Finset.mem_toList.mp hu)
    refine ⟨edge u _ (same u).symm (fun he => h _ (congrArg Fin.val he)), h (c v),
      fun he => congrArg (fun w => (r (c w)).val) (Fin.ext he : u = v), fun he => ?_⟩
    by_cases huv : u = v
    · exact Or.inl (congrArg Fin.val huv)
    · exact Or.inr (edge u v ((same u).symm.trans
        ((congrArg c (Fin.ext he : r (c u) = r (c v))).trans (same v))) huv)

/-! ### Checking the two lists on the input tapes -/

private abbrev Bits := List Bool

private def simple (N L : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit L ++ N)) L

private theorem simple_iff {N L : Bits} (hn : bitDecode N = some n) (he : bitDecode L = some E) :
    simple N L = true ↔ GraphColoring.WellFormed (n, E, n) := by
  have h : bitDecode (α := GraphColoring.GraphColoringInstance) (delimit N ++ (delimit L ++ N)) =
      some (n, E, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, Option.map_some]
  rw [simple, GraphColoring.Verification.gcCheck, h, he]
  exact ⟨fun ok => (GraphColoring.Verification.sound ok).1, identity_ok⟩

-- Search for either orientation, comparing decoded numbers, not their possibly noncanonical codes.
private def matchesEdge (p q : Bits) : Bool :=
  (decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))) ||
  (decide (decodeNat (firstFrame p) = decodeNat (afterFrame q)) &&
    decide (decodeNat (afterFrame p) = decodeNat (firstFrame q)))

private def joined (L a b : Bits) : Bool := anyF matchesEdge (delimit a ++ b) L

private theorem joined_iff {L : Bits} (he : bitDecode L = some E) (a b : Bits) :
    joined L a b = true ↔ Joined E (decodeNat a) (decodeNat b) := by
  have h : joined L a b = E.any (fun e => decide ((decodeNat a, decodeNat b) = e ∨
      (decodeNat b, decodeNat a) = e)) := by
    refine anyF_decode he ?_
    rintro q ⟨u, v⟩ hq
    obtain ⟨hu, hv⟩ := decode_pair_fields hq
    rw [Bool.eq_iff_iff]
    simp only [matchesEdge, firstFrame_delimit, afterFrame_delimit, Option.some.inj hu,
      Option.some.inj hv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
    tauto
  rw [h, List.any_eq_true, Joined]
  simp [and_or_left, exists_or]

-- All ordered pairs of entries of L, with a common edge list G as context.
private def pairs (p : Bits → Bits → Bits → Bool) (G L : Bits) : Bool :=
  allF (fun c a => allF (fun d b => p (firstFrame d) (afterFrame d) b)
    (delimit (firstFrame c) ++ a) (afterFrame c)) (delimit G ++ L) L

private theorem pairs_iff {p : Bits → Bits → Bits → Bool} {G L : Bits}
    (hL : bitDecode L = some R) (P : ℕ × ℕ → ℕ × ℕ → Prop)
    (hp : ∀ a b e f, bitDecode a = some e → bitDecode b = some f → (p G a b = true ↔ P e f)) :
    pairs p G L = true ↔ ∀ e ∈ R, ∀ f ∈ R, P e f := by
  classical
  have h : pairs p G L = R.all fun e => R.all fun f => decide (P e f) := by
    refine allF_decode hL fun a e ha => ?_
    simp only [firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hL fun b f hb => ?_
    rw [firstFrame_delimit, afterFrame_delimit, Bool.eq_iff_iff, decide_eq_true_eq,
      hp a b e f ha hb]
  simp only [h, List.all_eq_true, decide_eq_true_eq]

private def noCross (G a b : Bits) : Bool :=
  !(joined G (firstFrame a) (firstFrame b) && joined G (firstFrame a) (afterFrame b) &&
    joined G (afterFrame a) (firstFrame b) && joined G (afterFrame a) (afterFrame b))

private def compatible (G a b : Bits) : Bool :=
  joined G (firstFrame a) (afterFrame a) &&
    !decide (decodeNat (firstFrame a) = decodeNat (afterFrame b)) &&
    (!decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) ||
      decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))) &&
    (!decide (decodeNat (afterFrame a) = decodeNat (afterFrame b)) ||
      decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) ||
      joined G (firstFrame a) (firstFrame b))

private theorem cross_check {G : Bits} (he : bitDecode G = some E) :
    pairs noCross G G = true ↔ ∀ e ∈ E, ∀ f ∈ E, ¬ Cross E e f := by
  apply pairs_iff he
  rintro a b ⟨u, v⟩ ⟨r, s⟩ ha hb
  obtain ⟨hu, hv⟩ := decode_pair_fields ha
  obtain ⟨hr, hs⟩ := decode_pair_fields hb
  simp only [noCross, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true,
    joined_iff he, Option.some.inj hu, Option.some.inj hv, Option.some.inj hr, Option.some.inj hs,
    Cross, and_assoc]

private theorem links_check {G L : Bits} (he : bitDecode G = some E) (hl : bitDecode L = some R) :
    pairs compatible G L = true ↔ ∀ e ∈ R, ∀ f ∈ R, Compatible E e f := by
  apply pairs_iff hl
  rintro a b ⟨u, v⟩ ⟨r, s⟩ ha hb
  obtain ⟨hu, hv⟩ := decode_pair_fields ha
  obtain ⟨hr, hs⟩ := decode_pair_fields hb
  simp only [compatible, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    decide_eq_true_eq, joined_iff he, Option.some.inj hu, Option.some.inj hv, Option.some.inj hr,
    Option.some.inj hs, Compatible, ne_eq, imp_iff_not_or, and_assoc, or_assoc]

-- The witness contains the number of redirections and the list itself. The first field lets
-- the verifier check the binary sum without constructing a binary numeral from a frame count.
private def check (N G B D L : Bits) : Bool :=
  simple N G && !decide (decodeNat B = 0) && pairs noCross G G && simple N L &&
    decide (decodeNat B + decodeNat D = decodeNat N) && frameCountEq D L && pairs compatible G L

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := PartitionIntoCliquesInstance) q.1).isSome &&
    (bitDecode (α := ℕ × Edges) q.2).isSome &&
    check (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (afterFrame q.2)

private theorem verify_iff {x w : Bits} {d : ℕ} (hx : bitDecode x = some (n, E, K))
    (hw : bitDecode w = some (d, R)) : verify (x, w) = true ↔
      WellFormed (n, E, K) ∧ GraphColoring.WellFormed (n, R, n) ∧ K + R.length = n ∧
        R.length = d ∧ ∀ e ∈ R, ∀ f ∈ R, Compatible E e f := by
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hrest
  obtain ⟨hd, hl⟩ := decode_pair_fields hw
  simp only [verify, hx, hw, Option.isSome_some, check, Bool.and_eq_true, true_and,
    simple_iff hn he, simple_iff hn hl, cross_check he, links_check he hl, frameCountEq_decode hl,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Option.some.inj hn,
    Option.some.inj hk, Option.some.inj hd]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hg, hK⟩, hc⟩, hr⟩, heq⟩, rfl⟩, hp⟩
    exact ⟨⟨⟨hg, Nat.pos_of_ne_zero hK, Nat.le.intro heq⟩, (noCross_iff hg).mp hc⟩,
      hr, heq, rfl, hp⟩
  · rintro ⟨⟨⟨hg, hK, -⟩, hc⟩, hr, heq, rfl, hp⟩
    have hfree := (noCross_iff (n := n) (E := E) (K := K) hg).mpr hc
    exact ⟨⟨⟨⟨⟨⟨hg, hK.ne'⟩, hfree⟩, hr⟩, heq⟩, rfl⟩, hp⟩

/-! ### Polynomial running time -/

private theorem polySimple {N L : Bits → Bits} (hn : IsPolyTime N) (hl : IsPolyTime L) :
    IsPolyTime fun s => simple (N s) (L s) :=
  (polyPair (polyPack hn (polyPack hl hn)) hl).comp GraphColoring.Verification.isPolyTime_gcCheck

private theorem polyJoined {G a b : Bits → Bits} (hg : IsPolyTime G) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => joined (G s) (a s) (b s) := by
  have h₁ := polyFirstFrame.comp polyFirstFrame
  have h₂ := polyFirstFrame.comp polyAfterFrame
  have h₃ := polyAfterFrame.comp polyFirstFrame
  have h₄ := polyAfterFrame.comp polyAfterFrame
  have hm : IsPolyTime fun s => matchesEdge (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.and (polyNatEq h₁ h₃) (polyNatEq h₂ h₄))
      (combine Bool.and (polyNatEq h₁ h₄) (polyNatEq h₂ h₃))
  exact polyAnyF hm (polyPack ha hb) hg

private theorem polyPairs {p : Bits → Bits → Bits → Bool}
    (hp : IsPolyTime fun s => p (firstFrame (firstFrame s)) (afterFrame (firstFrame s))
      (afterFrame s)) {G L : Bits → Bits} (hg : IsPolyTime G) (hl : IsPolyTime L) :
    IsPolyTime fun s => pairs p (G s) (L s) := by
  have hrow : IsPolyTime fun s => allF (fun d b => p (firstFrame d) (afterFrame d) b)
      (delimit (firstFrame (firstFrame s)) ++ afterFrame s) (afterFrame (firstFrame s)) :=
    polyAllF (P := fun d b => p (firstFrame d) (afterFrame d) b) hp
      (polyPack (polyFirstFrame.comp polyFirstFrame) polyAfterFrame)
      (polyFirstFrame.comp polyAfterFrame)
  unfold pairs
  apply polyAllF _ (polyPack hg hl) hl
  exact hrow

private theorem polyCheck {N G B D L : Bits → Bits} (hn : IsPolyTime N) (hg : IsPolyTime G)
    (hb : IsPolyTime B) (hd : IsPolyTime D) (hl : IsPolyTime L) :
    IsPolyTime fun s => check (N s) (G s) (B s) (D s) (L s) := by
  have hE := polyFirstFrame.comp polyFirstFrame
  have hu := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have hv := (polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame
  have hr := polyAfterFrame.comp polyFirstFrame
  have hs := polyAfterFrame.comp polyAfterFrame
  have hc : IsPolyTime fun s => noCross (firstFrame (firstFrame s)) (afterFrame (firstFrame s))
      (afterFrame s) :=
    polyNotB (combine Bool.and (combine Bool.and (combine Bool.and
      (polyJoined hE hu hr) (polyJoined hE hu hs)) (polyJoined hE hv hr)) (polyJoined hE hv hs))
  have hp : IsPolyTime fun s => compatible (firstFrame (firstFrame s)) (afterFrame (firstFrame s))
      (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyJoined hE hu hv)
      (polyNotB (polyNatEq hu hs))) (combine Bool.or (polyNotB (polyNatEq hu hr))
        (polyNatEq hv hs))) (combine Bool.or (combine Bool.or (polyNotB (polyNatEq hv hs))
          (polyNatEq hu hr)) (polyJoined hE hu hr))
  have hk := polyNotB (polyNatEq hb (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polySimple hn hg) hk) (polyPairs hc hg hg)) (polySimple hn hl))
      (polyNatAdd hb hd hn)) (polyFrameCountEq hd hl)) (polyPairs hp hg hl)

private theorem polyVerify : IsPolyTime verify := by
  have hbits : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hbits
  have hw := polyAfterFrame.comp hbits
  have he : PolyDecodable Edges :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_prod he polyDecodable_nat)
  have hwit := polyDecodable_prod polyDecodable_nat he
  have ht := hx.comp polyAfterFrame
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hwit _ hw))
    (polyCheck (hx.comp polyFirstFrame) (ht.comp polyFirstFrame) (ht.comp polyAfterFrame)
      (hw.comp polyFirstFrame) (hw.comp polyAfterFrame))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
  have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [verify, enc, Function.comp_apply, afterFrame_delimit, firstFrame_delimit,
    unframeBits_encode]

/-! ### The certificate length and NP membership -/

private theorem short_links {x : Bits} (hx : bitDecode x = some (n, E, K))
    (hw : GraphColoring.WellFormed (n, R, n)) (hp : ∀ e ∈ R, ∀ f ∈ R, Compatible E e f) :
    (bitEncode (R.length, R)).length ≤ 20 * (x.length + 1) ^ 2 := by
  have hsub : R.toFinset ⊆ (E ++ E.map Prod.swap).toFinset := by
    intro e he
    have h := List.mem_toFinset.mp he
    apply List.mem_toFinset.mpr
    rcases (hp e h e h).1 with ha | ha
    · exact List.mem_append_left _ ha
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ha, rfl⟩)
  have hlen := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup hw.1, List.length_append, List.length_map] at hlen
  dsimp only at hlen
  have hE : E.length ≤ x.length := decoded_middle_list_length_le hx
  have hr : R.length ≤ 2 * x.length := by omega
  have hn := size_decodeNat_le (firstFrame x)
  rw [Option.some.inj (decode_pair_fields hx).1] at hn
  have hf := length_frames x
  have hsum := List.sum_le_length_nsmul
    (R.map fun e => 4 * e.1.size + 2 * e.2.size + 3) (6 * (x.length + 1) + 3) (by
      intro m hm
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      have hu := Nat.size_le_size (hw.2 e he).1.le
      have hv := Nat.size_le_size (hw.2 e he).2.1.le
      dsimp only at hu hv
      omega)
  simp only [List.length_map, smul_eq_mul] at hsum
  change (delimit (bitEncode R.length) ++ bitEncode R).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
    GraphColoring.Verification.encoded_pairs_length]
  have hd : R.length.size ≤ R.length := Nat.size_le.mpr Nat.lt_two_pow_self
  nlinarith [Nat.mul_le_mul_right (6 * (x.length + 1) + 3) hr]

/-- **PARTITION INTO CLIQUES belongs to NP for K₄-free graphs.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem partitionIntoCliquesK4Free_mem_NP :
    partitionIntoCliquesK4FreeDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PartitionIntoCliquesInstance) x with
  | none => simp [partitionIntoCliquesK4FreeDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [partitionIntoCliquesK4FreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨R, hr, heq, hp⟩ := links_of_feasible hw.1.2 hf
      refine ⟨bitEncode (R.length, R), ?_, (verify_iff hx (bitDecode_bitEncode _)).mpr
        ⟨hw, hr, heq, rfl, hp⟩⟩
      simpa using short_links hx hr hp
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := ℕ × Edges) w with
      | none => simp [verify, hw] at hv
      | some t =>
        obtain ⟨d, R⟩ := t
        obtain ⟨hi, hr, heq, -, hp⟩ := (verify_iff hx hw).mp hv
        exact ⟨hi, feasible_of_links hr heq hp⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesK4Free
