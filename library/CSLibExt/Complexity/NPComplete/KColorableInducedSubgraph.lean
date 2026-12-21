/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KColorableInducedSubgraphDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Combinatorics.Pigeonhole

/-!
# K-colorable induced subgraphs

`kColorableInducedSubgraph_npComplete` uses a sparse deletion certificate and reduces
CLIQUE by replacing each vertex of the complement with a clique of size `k`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KColorableInducedSubgraph

section Helpers

open InducedSubgraphWithPropertyPi GraphColoring.Verification
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MaximumWeightConnectedSubgraph (polyNatAdd size_decodeNat_le length_encode_list_le)
open IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)
private abbrev Inst := InducedSubgraphWithPropertyPiInstance
private abbrev Feasible (k : ℕ) := InducedSubgraphWithPropertyPiFeasible (colorableProperty k)

variable {n k t : ℕ} {E : List (ℕ × ℕ)}

private theorem feasible_iff (hk : 0 < k) (he : SimpleEdgeList n E) :
    Feasible k (n, E, t) ↔ ∃ S : Finset ℕ, S ⊆ Finset.range n ∧ t ≤ S.card ∧
      ∃ c : ℕ → Fin k, ∀ e ∈ E, e.1 ∈ S → e.2 ∈ S → c e.1 ≠ c e.2 := by
  classical
  constructor
  · rintro ⟨m, hm, f, ⟨C⟩⟩
    let g : Fin m → ℕ := fun i => (f i).val
    have hg : Function.Injective g := Fin.val_injective.comp f.injective
    let c := Function.extend g (fun i => C i) (fun _ => (⟨0, hk⟩ : Fin k))
    refine ⟨Finset.univ.image g, ?_, by simpa [Finset.card_image_of_injective _ hg] using hm,
      c, ?_⟩
    · intro v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_range.mpr (f i).isLt
    · rintro ⟨a, b⟩ hab ha hb
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
      simp only [c, hg.extend_apply]
      exact C.valid ⟨fun h => (he.2 _ hab).2.2.1 (congrArg Fin.val h), Or.inl hab⟩
  · rintro ⟨S, hs, ht, c, hc⟩
    let g := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let f : Fin S.card ↪ Fin n :=
      ⟨fun i => ⟨(g i).val, Finset.mem_range.mp (hs (g i).property)⟩,
        fun _ _ h => g.injective (Subtype.ext (congrArg Fin.val h))⟩
    refine ⟨S.card, ht, f, ⟨SimpleGraph.Coloring.mk (fun i => c (g i)) ?_⟩⟩
    intro i j h
    rcases h.2 with h | h
    · exact hc _ h (g i).property (g j).property
    · exact (hc _ h (g j).property (g i).property).symm

/-! ### Sparse deletion certificates -/

private abbrev Cert := ℕ × List ℕ × Edges × Edges × Edges

private def Valid (k : ℕ) (i : Inst) (w : Cert) : Prop :=
  let (n, E, t) := i
  let (b, D, F, A, B) := w
  0 < t ∧ t + b = n ∧ D.length ≤ b ∧ ok n n E A ∧ ok n k F B ∧
    ∀ e ∈ E, e.1 ∈ D ∨ e.2 ∈ D ∨ e ∈ F

private theorem valid_sound (hk : 0 < k) {w : Cert} (h : Valid k (n, E, t) w) :
    WellFormed (n, E, t) ∧ Feasible k (n, E, t) := by
  obtain ⟨b, D, F, A, B⟩ := w
  obtain ⟨ht, hb, hd, ha, hc, hcov⟩ := h
  have he : SimpleEdgeList n E := (sound ha).1
  obtain ⟨C⟩ := (sound hc).2
  refine ⟨⟨he, ht, show t ≤ n by omega⟩, (feasible_iff hk he).mpr
    ⟨Finset.range n \ D.toFinset, Finset.sdiff_subset, ?_, ?_⟩⟩
  · have := Finset.le_card_sdiff D.toFinset (Finset.range n)
    rw [Finset.card_range] at this
    have := List.toFinset_card_le D
    omega
  · refine ⟨fun a => if h : a < n then C ⟨a, h⟩ else ⟨0, hk⟩, ?_⟩
    intro e h h₁ h₂
    obtain ⟨hu, hv, hne, -⟩ := he.2 e h
    simp only [Finset.mem_sdiff, List.mem_toFinset] at h₁ h₂
    simp only [dite_eq_left hu, dite_eq_left hv]
    exact C.valid ⟨fun eq => hne (congrArg Fin.val eq),
      Or.inl (((hcov e h).resolve_left h₁.2).resolve_left h₂.2)⟩

private theorem small_colors {r : ℕ} (he : SimpleEdgeList n E)
    (hc : GraphColoring.GraphColoringFeasible (n, E, k)) (hl : E.length ≤ r) :
    ∃ A, ok n k E A ∧ (bitEncode A).length ≤ r * (12 * r + 3) := by
  obtain ⟨A, ha, hlen, hm⟩ := complete he hc
  exact ⟨A, ha, (witness_length_le A _ hm).trans (Nat.mul_le_mul (by omega) (by omega))⟩

private theorem valid_complete (hk : 0 < k) {x : Bits} (hx : bitDecode x = some (n, E, t))
    (hw : WellFormed (n, E, t)) (hf : Feasible k (n, E, t)) :
    ∃ w, Valid k (n, E, t) w ∧ (bitEncode w).length ≤ 100 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨he, ht, htn⟩ := hw
  change SimpleEdgeList n E at he
  change t ≤ n at htn
  obtain ⟨S, hs, hcard, c, hc⟩ := (feasible_iff hk he).mp hf
  let U := (E.map Prod.fst ++ E.map Prod.snd).toFinset
  let D := (U ∩ (Finset.range n \ S)).toList
  let F := E.filter fun e => decide (e.1 ∈ S ∧ e.2 ∈ S)
  have hF : SimpleEdgeList n F := by
    refine ⟨he.1.filter _, fun e h => ?_⟩
    obtain ⟨hu, hv, hn, hr⟩ := he.2 e (List.mem_filter.mp h).1
    exact ⟨hu, hv, hn, fun h' => hr (List.mem_filter.mp h').1⟩
  have col : GraphColoring.GraphColoringFeasible (n, F, k) := by
    have aux (a b : Fin n) (h : (a.val, b.val) ∈ F) : c a ≠ c b := by
      simp only [F, List.mem_filter, decide_eq_true_eq] at h
      exact hc _ h.1 h.2.1 h.2.2
    exact ⟨SimpleGraph.Coloring.mk (fun a => c a) fun {a b} h =>
      h.2.elim (aux a b) fun h' => (aux b a h').symm⟩
  have hl := decoded_middle_list_length_le hx
  have hlF : F.length ≤ x.length := List.filter_sublist.length_le.trans hl
  obtain ⟨A, ha, hA⟩ := small_colors (k := n) he
    ⟨SimpleGraph.Coloring.mk id fun {_ _} h => h.ne⟩ hl
  obtain ⟨B, hb, hB⟩ := small_colors hF col hlF
  refine ⟨(n - t, D, F, A, B), ⟨ht, by omega, ?_, ha, hb, ?_⟩, ?_⟩
  · unfold D
    rw [Finset.length_toList]
    apply (Finset.card_le_card Finset.inter_subset_right).trans
    rw [Finset.card_sdiff_of_subset hs, Finset.card_range]
    omega
  · intro e h
    have hu : e.1 ∈ U := List.mem_toFinset.mpr
      (List.mem_append_left _ (List.mem_map.mpr ⟨e, h, rfl⟩))
    have hv : e.2 ∈ U := List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_map.mpr ⟨e, h, rfl⟩))
    simp only [D, Finset.mem_toList, Finset.mem_inter, hu, hv, true_and,
      Finset.mem_sdiff, Finset.mem_range, (he.2 e h).1, (he.2 e h).2.1, F, List.mem_filter,
      h, decide_eq_true_eq]
    tauto
  · have hn : n.size ≤ x.length + 1 := by
      have hn : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
      rw [← hn]
      exact (size_decodeNat_le _).trans (by have := length_frames x; omega)
    have hd : D.length ≤ 2 * x.length := by
      unfold D
      rw [Finset.length_toList]
      refine (Finset.card_le_card Finset.inter_subset_left).trans
        ((List.toFinset_card_le _).trans ?_)
      rw [List.length_append, List.length_map, List.length_map]
      omega
    have hD := length_encode_list_le (x.length + 1) D fun a h => by
      simp only [D, Finset.mem_toList, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_range] at h
      exact (BinaryNatEncoding.length_bitEncode a).le.trans ((Nat.size_le_size h.2.1.le).trans hn)
    have hG := length_encode_list_le (3 * (x.length + 1) + 1) F fun e h => by
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      have := (Nat.size_le_size (hF.2 e h).1.le).trans hn
      have := (Nat.size_le_size (hF.2 e h).2.1.le).trans hn
      omega
    have := hD.trans (Nat.mul_le_mul_right _ hd)
    have := hG.trans (Nat.mul_le_mul_right _ hlF)
    have := (Nat.size_le_size (Nat.sub_le n t)).trans hn
    change (delimit (bitEncode (n - t)) ++ (delimit (bitEncode D) ++
      (delimit (bitEncode F) ++ (delimit (bitEncode A) ++ bitEncode B)))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    nlinarith

/-! ### Checking the certificate on raw frames -/

private def containsEdge (l a b : Bits) :=
  anyF (fun p q => decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))) (delimit a ++ b) l

private theorem containsEdge_spec {l : Bits} (h : bitDecode l = some E) (a b : Bits) :
    containsEdge l a b ↔ (decodeNat a, decodeNat b) ∈ E := by
  unfold containsEdge
  rw [anyF_decode (Q := fun e => decide ((decodeNat a, decodeNat b) = e)) h]
  · simp
  · intro q e he
    obtain ⟨h₁, h₂⟩ := decode_pair_fields he
    simp [Option.some.inj h₁, Option.some.inj h₂, Prod.ext_iff]

private theorem polyContainsEdge {l a b : Bits → Bits} (hl : IsPolyTime l)
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun x => containsEdge (l x) (a x) (b x) := by
  have u := polyFirstFrame
  have v := polyAfterFrame
  exact polyAnyF (combine Bool.and (polyNatEq (u.comp u) (v.comp u))
    (polyNatEq (u.comp v) (v.comp v))) (polyPack ha hb) hl

private def deleted (d a : Bits) :=
  anyF (fun p q => decide (decodeNat p = decodeNat q)) a d

private theorem deleted_spec {d : Bits} {D : List ℕ} (h : bitDecode d = some D) (a : Bits) :
    deleted d a ↔ decodeNat a ∈ D := by
  unfold deleted
  rw [anyF_decode (Q := fun i => decide (decodeNat a = i)) h]
  · simp
  · intro q i hi
    rw [Option.some.inj hi]

private def covered (p e : Bits) :=
  deleted (firstFrame p) (firstFrame e) || (deleted (firstFrame p) (afterFrame e) ||
    containsEdge (afterFrame p) (firstFrame e) (afterFrame e))

private def check (k : ℕ) (x w : Bits) :=
  let N := firstFrame x
  let L := firstFrame (afterFrame x)
  let T := afterFrame (afterFrame x)
  let b := firstFrame w
  let d := firstFrame (afterFrame w)
  let r := afterFrame (afterFrame w)
  let f := firstFrame r
  decide (decodeNat [] < decodeNat T) && (decide (decodeNat T + decodeNat b = decodeNat N) &&
    (!frameLt b d && (gcCheck (delimit N ++ (delimit L ++ N)) (firstFrame (afterFrame r)) &&
      (gcCheck (delimit N ++ (delimit f ++ bitEncode k)) (afterFrame (afterFrame r)) &&
        allF covered (delimit d ++ f) L))))

private theorem check_spec {x w : Bits} {z : Cert} (hx : bitDecode x = some (n, E, t))
    (hw : bitDecode w = some z) : check k x w ↔ Valid k (n, E, t) z := by
  obtain ⟨b, D, F, A, B⟩ := z
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, ht⟩ := decode_pair_fields hr
  obtain ⟨hb, hs⟩ := decode_pair_fields hw
  obtain ⟨hd, hu⟩ := decode_pair_fields hs
  obtain ⟨hf, hv⟩ := decode_pair_fields hu
  obtain ⟨ha, hc⟩ := decode_pair_fields hv
  simp only [check, Valid, Bool.and_eq_true, frameLt_decode hd, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, decide_eq_true_eq, gcCheck,
    Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, hn, he, hf, ha, hc, bitDecode_bitEncode, Option.map_some,
    Option.some.inj ht, Option.some.inj hb, Option.some.inj hn]
  rw [allF_decode (Q := fun e => decide (e.1 ∈ D ∨ e.2 ∈ D ∨ e ∈ F)) he]
  · simp only [List.all_eq_true, decide_eq_true_eq]
    rfl
  · intro q e h
    obtain ⟨h₁, h₂⟩ := decode_pair_fields h
    rw [Bool.eq_iff_iff]
    simp only [covered, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, deleted_spec hd,
      containsEdge_spec hf, Option.some.inj h₁, Option.some.inj h₂, Prod.mk.eta, decide_eq_true_eq]

private theorem polyCheck (k : ℕ) {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => check k (x s) (w s) := by
  have u := polyFirstFrame
  have v := polyAfterFrame
  have hd {a : Bits → Bits} (ha : IsPolyTime a) :
      IsPolyTime fun s => deleted (firstFrame (firstFrame s)) (a s) :=
    polyAnyF (polyNatEq u v) ha (u.comp u)
  have hcov : IsPolyTime fun s => covered (firstFrame s) (afterFrame s) :=
    combine Bool.or (hd (v.comp u)) (combine Bool.or (hd (v.comp v))
      (polyContainsEdge (u.comp v) (v.comp u) (v.comp v)))
  have hn := hx.comp u
  have hl := (hx.comp v).comp u
  have ht := (hx.comp v).comp v
  have hs := hw.comp v
  have hr := hs.comp v
  have hf := hr.comp u
  have ha := (hr.comp v).comp u
  have hc := (hr.comp v).comp v
  exact combine Bool.and (polyNatLt (polyConst []) ht)
    (combine Bool.and (polyNatAdd ht (hw.comp u) hn)
      (combine Bool.and (polyNotB (polyFrameLt (hw.comp u) (hs.comp u)))
        (combine Bool.and ((polyPair (polyPack hn (polyPack hl hn)) ha).comp isPolyTime_gcCheck)
          (combine Bool.and
            ((polyPair (polyPack hn (polyPack hf (polyConst (bitEncode k)))) hc).comp
            isPolyTime_gcCheck) (polyAllF hcov (polyPack (hs.comp u) hf) hl)))))

private def verify (k : ℕ) (q : Bits × Bits) :=
  (bitDecode (α := Inst) q.1).isSome &&
    ((bitDecode (α := Cert) q.2).isSome && check k q.1 q.2)

private theorem polyVerify (k : ℕ) : IsPolyTime (verify k) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have a := polyDecodable_nat
  have e := polyDecodable_list (polyDecodable_prod a a)
  have i : PolyDecodable Inst := polyDecodable_prod a (polyDecodable_prod e a)
  have c : PolyDecodable Cert := polyDecodable_prod a (polyDecodable_prod (polyDecodable_list a)
    (polyDecodable_prod e (polyDecodable_prod e e)))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (combine Bool.and (i _ hx) (combine Bool.and (c _ hw) (polyCheck k hx hw))) ?_
  rintro ⟨x, w⟩
  have eq : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [eq, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem membership (hk : 0 < k) : kColorableInducedSubgraphDec k ∈ NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, verify k, polyVerify k, fun x => ?_⟩
  unfold kColorableInducedSubgraphDec inducedSubgraphWithPropertyPiDec
  cases hx : bitDecode (α := Inst) x with
  | none => simp [verify, hx]
  | some i =>
    obtain ⟨n, E, t⟩ := i
    simp only [decide_eq_true_eq, verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨z, hz, hl⟩ := valid_complete hk hx hw hf
      exact ⟨bitEncode z, by simpa using hl, by simp, (check_spec hx (bitDecode_bitEncode z)).2 hz⟩
    · rintro ⟨w, -, hd, hv⟩
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hd
      exact valid_sound hk ((check_spec hx hz).1 hv)

/-! ### Replacing each vertex of the complement by a clique -/

open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction

private def conflict (k : ℕ) (l : Bits) (a b : ℕ) :=
  decide (a < b) && !containsEdge l (encodeNat (a / k)) (encodeNat (b / k))

private def expansion (k n : ℕ) (l : Bits) :=
  ((List.range (k * n)) ×ˢ (List.range (k * n))).filter fun e => conflict k l e.1 e.2

private theorem simple_expansion (k n : ℕ) (l : Bits) :
    SimpleEdgeList (k * n) (expansion k n l) := by
  refine ⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩
  rintro ⟨a, b⟩ h
  simp only [expansion, List.mem_filter, List.mem_product, List.mem_range, conflict,
    Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1.1, h.1.2, h.2.1.ne, fun hr => h.2.1.not_gt hr.2.1⟩

private theorem expansion_mem {a b : ℕ} :
    (a, b) ∈ expansion k n (bitEncode E) ↔
      a < k * n ∧ b < k * n ∧ a < b ∧ (a / k, b / k) ∉ E := by
  simp only [expansion, List.mem_filter, List.mem_product, List.mem_range, conflict,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true,
    containsEdge_spec (bitDecode_bitEncode E), decode_encodeNat, and_assoc]

private theorem lift_clique (hk : 0 < k) {S : Finset ℕ} (hs : ∀ a ∈ S, a < n)
    (ht : S.card = t) (hc : ∀ a ∈ S, ∀ b ∈ S, a < b → (a, b) ∈ E) :
    Feasible k (k * n, expansion k n (bitEncode E), k * t) := by
  let P := S ×ˢ Finset.range k
  let f : ℕ × ℕ → ℕ := fun p => k * p.1 + p.2
  have div (p) (hp : p ∈ P) : f p / k = p.1 := by
    have := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    unfold f
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt this, Nat.add_zero]
  have inj : Set.InjOn f P := by
    intro p hp q hq h
    have eq := (div p hp).symm.trans ((congrArg (· / k) h).trans (div q hq))
    exact Prod.ext eq (Nat.add_left_cancel (show k * p.1 + p.2 = k * p.1 + q.2 by
      simpa only [f, eq] using h))
  let T := P.image f
  have proj {a} (ha : a ∈ T) : a / k ∈ S := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    rw [div p hp]
    exact (Finset.mem_product.mp hp).1
  refine (feasible_iff hk (simple_expansion ..)).mpr
    ⟨T, ?_, ?_, fun a => ⟨a % k, Nat.mod_lt _ hk⟩, ?_⟩
  · intro a ha
    rw [Finset.mem_range, mul_comm, ← Nat.div_lt_iff_lt_mul hk]
    exact hs _ (proj ha)
  · rw [show T.card = P.card from Finset.card_image_of_injOn inj]
    simp [P, ht, mul_comm]
  · rintro ⟨a, b⟩ h ha hb eq
    obtain ⟨-, -, hab, hno⟩ := expansion_mem.mp h
    have hmod : a % k = b % k := congrArg Fin.val eq
    apply hno
    refine hc _ (proj ha) _ (proj hb) ((Nat.div_le_div_right hab.le).lt_of_ne ?_)
    intro hd
    have := Nat.mod_add_div a k
    rw [hd, hmod, Nat.mod_add_div] at this
    exact hab.ne this.symm

private theorem project_color (hk : 0 < k) (he : SimpleEdgeList n E)
    (hf : Feasible k (k * n, expansion k n (bitEncode E), k * t)) :
    ∃ S : Finset ℕ, (∀ a ∈ S, a < n) ∧ S.card = t ∧
      ∀ a ∈ S, ∀ b ∈ S, a < b → (a, b) ∈ E := by
  obtain ⟨T, hr, ht, c, hc⟩ := (feasible_iff hk (simple_expansion ..)).mp hf
  obtain ⟨j, -, hj⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := T) (t := Finset.univ) (f := c) (b := t) (fun _ _ => Finset.mem_univ _)
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (by simpa using ht)
  obtain ⟨U, hu, hsize⟩ := Finset.exists_subset_card_eq hj
  have mem {a} (ha : a ∈ U) := Finset.mem_filter.mp (hu ha)
  have lt {a} (ha : a ∈ U) := Finset.mem_range.mp (hr (mem ha).1)
  have edge {a b} (ha : a ∈ U) (hb : b ∈ U) (hab : a < b) : (a / k, b / k) ∈ E := by
    by_contra h
    exact hc (a, b) (expansion_mem.mpr ⟨lt ha, lt hb, hab, h⟩) (mem ha).1 (mem hb).1
      ((mem ha).2.trans (mem hb).2.symm)
  have inj : Set.InjOn (· / k) (U : Set ℕ) := by
    intro a ha b hb eq
    rcases lt_trichotomy a b with h | h | h
    · exact ((he.2 _ (edge ha hb h)).2.2.1 eq).elim
    · exact h
    · exact ((he.2 _ (edge hb ha h)).2.2.1 eq.symm).elim
  refine ⟨U.image (· / k), ?_, (Finset.card_image_of_injOn inj).trans hsize, ?_⟩
  · intro a ha
    obtain ⟨u, h, rfl⟩ := Finset.mem_image.mp ha
    rw [Nat.div_lt_iff_lt_mul hk, mul_comm]
    exact lt h
  · intro a ha b hb hab
    obtain ⟨u, h, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, g, rfl⟩ := Finset.mem_image.mp hb
    exact edge h g (lt_of_not_ge fun h' => hab.not_ge (Nat.div_le_div_right h'))

/-! ### Polynomial-time emission -/

-- Count blocks of k bits with a finite remainder register.
private theorem polyQuotient (hk : 0 < k) :
    IsPolyTime fun x : Bits => List.replicate (x.length / k) false := by
  let z : Fin k := ⟨0, hk⟩
  let step (q : Fin k) (_ : Bool) : Fin k × Bits :=
    if h : q.val + 1 < k then (⟨q.val + 1, h⟩, []) else (z, [false])
  have run (x : Bits) (q : Fin k) :
      scan step (fun _ => []) q x = List.replicate ((x.length + q.val) / k) false := by
    induction x generalizing q with
    | nil => simp [scan, Nat.div_eq_of_lt q.isLt]
    | cons b x ih =>
      rw [scan, List.length_cons]
      by_cases h : q.val + 1 < k
      · simp only [step, h, dite_true, List.nil_append, ih, Nat.add_assoc, Nat.add_comm 1]
      · have he : x.length + 1 + q.val = x.length + k := by omega
        simp only [step, h, dite_false, ih, he, Nat.add_div_right _ hk, z,
          Nat.add_zero, List.replicate_succ, List.singleton_append]
  convert polyScan step (fun _ => []) z using 2 with x
  rw [run, show z.val = 0 from rfl, Nat.add_zero]

private theorem binaryLength {x : Bits → Bits} (h : IsPolyTime x) :
    IsPolyTime fun s => encodeNat (x s).length := by
  have hf (l : Bits) : firstFrame (delimit l) = l := by simpa using firstFrame_delimit l []
  simpa only [Function.comp_def, hf] using
    (h.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame

private theorem polyConflict (hk : 0 < k) {l a b : Bits → Bits}
    (hl : IsPolyTime l) (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => conflict k (l s) (a s).length (b s).length := by
  have h := polyNatLt (binaryLength ha) (binaryLength hb)
  simp only [decode_encodeNat] at h
  have hq {x : Bits → Bits} (hx : IsPolyTime x) :
      IsPolyTime fun s => encodeNat ((x s).length / k) := by
    simpa only [Function.comp_def, List.length_replicate] using
      binaryLength (hx.comp (polyQuotient hk))
  exact combine Bool.and h (polyNotB (polyContainsEdge hl (hq ha) (hq hb)))

private theorem emit (k n : ℕ) (l : Bits) : bitEncode (expansion k n l) =
    (List.range (k * n)).flatMap fun a => (List.range (k * n)).flatMap fun b =>
      if conflict k l a b then delimit (delimit (encodeNat a) ++ encodeNat b) else [] := by
  let keep (e : ℕ × ℕ) := conflict k l e.1 e.2
  have aux (es : Edges) : bitEncode (es.filter keep) =
      es.flatMap fun e => if keep e then delimit (bitEncode e) else [] := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.filter_cons, List.flatMap_cons]
      split
      · change delimit (bitEncode e) ++ bitEncode (es.filter keep) = _
        rw [ih]
      · exact ih
  change bitEncode ((List.product _ _).filter keep) = _
  rw [aux]
  simp only [List.product, List.flatMap_assoc, List.flatMap_map]
  rfl

private def field (take : Bool) : Bits → Bits :=
  scan (fun q b => (q && b, if take then if q && b then [false] else []
    else if q then [] else [b])) (fun _ => []) true

private theorem field_spec (take : Bool) (m : ℕ) (l : Bits) :
    field take (List.replicate m true ++ false :: l) =
      if take then List.replicate m false else l := by
  unfold field
  induction m with
  | zero =>
    cases take <;> simp only [List.replicate_zero, List.nil_append, scan] <;>
      induction l <;> simp_all [scan]
  | succ m ih =>
    cases take
    · exact ih
    · exact congrArg (false :: ·) ih

private def scale (k : ℕ) (x : Bits) := List.replicate (k * (field true x).length) false

private theorem polyScale (k : ℕ) : IsPolyTime (scale k) := by
  have h : IsPolyTime (field true) := polyScan _ _ _
  let step (_ : Unit) (_ : Bool) := ((), List.replicate k false)
  have run (l : Bits) : scan step (fun _ => []) () l = List.replicate (k * l.length) false := by
    induction l with
    | nil => simp [scan]
    | cons b l ih =>
      rw [scan, List.length_cons, Nat.mul_succ, Nat.add_comm, List.replicate_add]
      exact congrArg (List.replicate k false ++ ·) ih
  have eq : scale k = scan step (fun _ => []) () ∘ field true :=
    funext fun x => (run (field true x)).symm
  rw [eq]
  exact h.comp (polyScan step (fun _ => []) ())

private def edgeData (x : Bits) := firstFrame (afterFrame (cliqueToDensest x))

private def convertGraph (k : ℕ) (x : Bits) :=
  if (field true x).isEmpty then bitEncode ((1, [], 1) : Inst)
  else bitEncode ((k * (field true (field false x)).length,
    expansion k (field true (field false x)).length (edgeData x),
    k * (field true x).length) : Inst)

private theorem polyConvert (hk : 0 < k) : IsPolyTime (convertGraph k) := by
  have ht : IsPolyTime (field true) := polyScan _ _ _
  have hr : IsPolyTime (field false) := polyScan _ _ _
  have hn := hr.comp (polyScale k)
  have hl : IsPolyTime edgeData :=
    (isPolyTime_cliqueToDensest.comp polyAfterFrame).comp polyFirstFrame
  have he : IsPolyTime fun x =>
      bitEncode (expansion k (field true (field false x)).length (edgeData x)) := by
    simp only [emit]
    apply polyFlatMapRange hn
    apply polyFlatMapRange (polyAfterFrame.comp hn)
    have ha := polyAfterFrame.comp polyFirstFrame
    have hb := polyFirstFrame
    exact polyIte (polyConflict hk ((polyAfterFrame.comp polyAfterFrame).comp hl) ha hb)
      ((polyPack (binaryLength ha) (binaryLength hb)).comp polyDelimit) (polyConst [])
  have h := polyPack (binaryLength hn) (polyPack he (binaryLength (polyScale k)))
  simp only [Function.comp_def, scale, List.length_replicate] at h
  exact polyIte (ht.comp polyIsEmpty) (polyConst (bitEncode ((1, [], 1) : Inst))) h

private theorem accepts (i : Inst) :
    kColorableInducedSubgraphDec k (bitEncode i) ↔ WellFormed i ∧ Feasible k i := by
  simp only [kColorableInducedSubgraphDec, inducedSubgraphWithPropertyPiDec,
    bitDecode_bitEncode, decide_eq_true_eq]

private theorem convert_correct (hk : 0 < k) {bits : Bits}
    (hb : bits.length = (pairs n).length) :
    cliqueDec (encodeKG t n bits) =
      kColorableInducedSubgraphDec k (convertGraph k (encodeKG t n bits)) := by
  classical
  let L := edgesOfBits n bits
  have data : edgeData (encodeKG t n bits) = bitEncode L := by
    simp only [edgeData, cliqueToDensest, decodeKG_encodeKG, hb, ite_true]
    change firstFrame (afterFrame (delimit (bitEncode n) ++
      (delimit (bitEncode L) ++ bitEncode (t, t.choose 2)))) = _
    rw [afterFrame_delimit, firstFrame_delimit]
  apply Bool.eq_iff_iff.mpr
  rw [cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb, exists_natClique_iff,
    convertGraph, data]
  simp only [encodeKG, field_spec, Bool.false_eq_true, ite_false, ite_true,
    List.length_replicate, List.isEmpty_replicate, decide_eq_true_eq]
  by_cases ht : t = 0
  · subst t
    simp only [ite_true, accepts]
    have he : SimpleEdgeList 1 [] := by simp [SimpleEdgeList]
    have hf : Feasible k (1, [], 1) :=
      (feasible_iff hk he).mpr ⟨Finset.range 1, Finset.Subset.refl _, by simp,
        fun _ => ⟨0, hk⟩, by simp⟩
    exact iff_of_true ⟨∅, by simp⟩ ⟨⟨he, by decide, by decide⟩, hf⟩
  · rw [ite_eq_right ht, accepts]
    constructor
    · rintro ⟨S, hs, hcard, hc⟩
      have htn : t ≤ n := by
        rw [← hcard, ← Finset.card_range n]
        exact Finset.card_le_card fun a h => Finset.mem_range.mpr (hs a h)
      refine ⟨⟨simple_expansion .., Nat.mul_pos hk (Nat.pos_of_ne_zero ht),
        Nat.mul_le_mul_left k htn⟩, lift_clique hk hs hcard ?_⟩
      intro a ha b hb' hab
      exact (mem_edges hb hab (hs b hb')).mpr (hc a ha b hb' hab)
    · rintro ⟨-, hf⟩
      have he : SimpleEdgeList n L := wellFormed_edges n t bits
      obtain ⟨S, hs, hcard, hc⟩ := project_color hk he hf
      refine ⟨S, hs, hcard, fun a ha b hb' hab => ?_⟩
      exact (mem_edges hb hab (hs b hb')).mp (hc a ha b hb' hab)

private theorem hardness (hk : 0 < k) :
    Cslib.Complexity.NPHard (kColorableInducedSubgraphDec k) := by
  refine Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    ⟨convertGraph k ∘ reduceClique, isPolyTime_reduceClique.comp (polyConvert hk), ?_⟩
  intro x
  rw [satDec_eq_cliqueDec_reduceClique, Function.comp_apply, reduceClique]
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact convert_correct hk (t := 1) (n := 0) (bits := []) rfl
  | some φ =>
    unfold toClique
    exact convert_correct hk (by simp [cliqueBits])

end Helpers

/-- **K-COLORABLE INDUCED SUBGRAPH is NP-complete** for every fixed `k ≥ 1`. Source: Garey and
Johnson (1979), [GT21]; Lewis and Yannakakis (1980); Crescenzi and Kann, MAXIMUM K-COLORABLE INDUCED
SUBGRAPH. -/
public theorem kColorableInducedSubgraph_npComplete (k : ℕ) (hk : 0 < k) :
    kColorableInducedSubgraphDec k ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L (kColorableInducedSubgraphDec k)
    := ⟨membership hk, hardness hk⟩

end MetaMathlibExt.Complexity.NPComplete.KColorableInducedSubgraph
