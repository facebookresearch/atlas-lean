/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MetricDimensionSplitGraphsDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ZeroForcingNumberHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryRange
import CSLibExt.Computability.Complexity.BoolClosure
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Finset.Preimage

/-!
# SAT reduces to metric dimension on split graphs

Start with VERTEX COVER. The clique contains a vertex `V` for each original vertex and
pairs of twins `C`. The independent side contains a pair `E` for each input edge and
pairs of twins `D`. The two copies of `C 0` are universal, so distances between different
vertices are determined by adjacency.

Each twin pair costs one landmark. The adjacencies to those landmarks distinguish all
remaining vertices except for the two copies of each `E`. The copies differ only at the
original endpoints. A landmark on either copy can also be charged to an endpoint.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MetricDimensionSplitGraphs

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetricDimension (Graph MetricDimensionInstance MetricDimensionFeasible)

private inductive Tag
  | C (copy : Bool) | V | D (copy : Bool) | E (copy : Bool)
  deriving DecidableEq

private abbrev Site := Tag × ℕ

private def width (n p : ℕ) := n + p + 4

private def size (n p : ℕ) :=
  let m := width n p
  m + m + n + m + m + p + p

private def bound (n p : ℕ) : Tag → ℕ
  | .C _ | .D _ => width n p
  | .V => n
  | .E _ => p

private def offset (n p : ℕ) : Tag → ℕ
  | .C false => 0
  | .C true => width n p
  | .V => width n p + width n p
  | .D false => let m := width n p; m + m + n
  | .D true => let m := width n p; m + m + n + m
  | .E false => let m := width n p; m + m + n + m + m
  | .E true => let m := width n p; m + m + n + m + m + p

private def label (n p : ℕ) (a : Site) := offset n p a.1 + a.2

private def sites (n p : ℕ) : List Site :=
  let m := width n p
  (List.range m).map (.C false, ·) ++ (List.range m).map (.C true, ·) ++
    (List.range n).map (.V, ·) ++ (List.range m).map (.D false, ·) ++
    (List.range m).map (.D true, ·) ++ (List.range p).map (.E false, ·) ++
    (List.range p).map (.E true, ·)

private theorem mem_sites {n p : ℕ} {a : Site} : a ∈ sites n p ↔ a.2 < bound n p a.1 := by
  rcases a with ⟨((_ | _) | _ | (_ | _) | (_ | _)), i⟩ <;> simp [sites, bound]

private theorem labels (n p : ℕ) : (sites n p).map (label n p) = List.range (size n p) := by
  simp only [sites, size, List.map_append, List.map_map, Function.comp_def, label, offset,
    Nat.zero_add, List.range_add]
  rw [show (List.range (width n p)).map (fun x => x) = _ from List.map_id _]

private theorem label_inj {n p : ℕ} {a b : Site} (ha : a ∈ sites n p) (hb : b ∈ sites n p) :
    label n p a = label n p b → a = b :=
  List.inj_on_of_nodup_map (by rw [labels]; exact List.nodup_range) ha hb

private theorem label_lt {n p : ℕ} {a : Site} (ha : a ∈ sites n p) : label n p a < size n p :=
  List.mem_range.mp (by rw [← labels]; exact List.mem_map_of_mem ha)

private def ends (es : Bits) (i : ℕ) : ℕ × ℕ :=
  let e := frameAt (encodeNat i) es
  (decodeNat (firstFrame e), decodeNat (afterFrame e))

private def count (es : Bits) := (frameMarks es).length

private theorem count_encode (es : List (ℕ × ℕ)) : count (bitEncode es) = es.length := by
  change (frameMarks ((es.map bitEncode).map delimit).flatten).length = _
  rw [frameMarks_frames, List.length_replicate, List.length_map]

private theorem ends_encode (es : List (ℕ × ℕ)) {j : ℕ} (hj : j < es.length) :
    ends (bitEncode es) j = es[j] := by
  have hd := frameAt_decode (bitDecode_bitEncode es) (j := encodeNat j) (by simpa)
  simp only [decode_encodeNat] at hd
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hd
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

-- On the clique we allow the diagonal here; edge emission retains only increasing pairs.
private def link (es : Bits) : Site → Site → Bool
  | (.C _, i), (.D _, j) | (.D _, j), (.C _, i) => decide (i = 0 ∨ i = j)
  | (.V, i), (.D _, j) | (.D _, j), (.V, i) => decide (j = 0 ∨ j = i + 1)
  | (.C _, i), (.E _, j) | (.E _, j), (.C _, i) => decide (i = 0 ∨ i = 1 ∨ i = j + 2)
  | (.V, i), (.E b, j) | (.E b, j), (.V, i) =>
      b && decide (i = (ends es j).1 ∨ i = (ends es j).2)
  | (.C _, _), _ | (.V, _), _ => true
  | _, _ => false

private theorem link_comm (es : Bits) (a b : Site) : link es a b = link es b a := by
  rcases a with ⟨(_ | _ | _ | _), i⟩ <;> rcases b with ⟨(_ | _ | _ | _), j⟩ <;> rfl

private def keep (es : Bits) (n p : ℕ) (ab : Site × Site) : Bool :=
  decide (label n p ab.1 < label n p ab.2) && link es ab.1 ab.2

private def edges (es : Bits) (n p : ℕ) :=
  ((sites n p ×ˢ sites n p).filter (keep es n p)).map (Prod.map (label n p) (label n p))

private abbrev instanceOf (es : Bits) (n p k : ℕ) : MetricDimensionInstance :=
  (size n p, edges es n p, width n p + width n p + k)

private def target (es : Bits) (n k : ℕ) := instanceOf es n (count es) k

/-! ### The numbered graph and its distances -/

variable {n p k : ℕ} {es : Bits}

private theorem exists_site (v : Fin (size n p)) :
    ∃ a ∈ sites n p, label n p a = v.val :=
  List.mem_map.mp (by rw [labels]; exact List.mem_range.mpr v.isLt)

private noncomputable def site (v : Fin (size n p)) := (exists_site v).choose

private theorem site_mem (v : Fin (size n p)) : site v ∈ sites n p :=
  (exists_site v).choose_spec.1

private theorem site_label (v : Fin (size n p)) : label n p (site v) = v.val :=
  (exists_site v).choose_spec.2

private theorem site_inj : Function.Injective (@site n p) := by
  intro a b h
  exact Fin.ext ((site_label a).symm.trans ((congrArg _ h).trans (site_label b)))

private theorem site_surj {a : Site} (ha : a ∈ sites n p) :
    ∃ v : Fin (size n p), site v = a :=
  ⟨⟨_, label_lt ha⟩, label_inj (site_mem _) ha (site_label _)⟩

private theorem edge_at (u v : Fin (size n p)) : (u.val, v.val) ∈ edges es n p ↔
    u < v ∧ link es (site u) (site v) = true := by
  constructor
  · intro he
    obtain ⟨⟨a, b⟩, hm, eq⟩ := List.mem_map.mp he
    obtain ⟨hm, ht⟩ := List.mem_filter.mp hm
    obtain ⟨ha, hb⟩ := List.mem_product.mp hm
    obtain ⟨ea, eb⟩ := Prod.mk.inj eq
    obtain rfl := label_inj ha (site_mem u) (ea.trans (site_label u).symm)
    obtain rfl := label_inj hb (site_mem v) (eb.trans (site_label v).symm)
    simpa only [keep, Bool.and_eq_true, decide_eq_true_eq, site_label, Fin.lt_def] using ht
  · intro h
    refine List.mem_map.mpr ⟨(site u, site v), List.mem_filter.mpr
      ⟨List.mem_product.mpr ⟨site_mem _, site_mem _⟩, ?_⟩, Prod.ext (site_label u) (site_label v)⟩
    simpa only [keep, Bool.and_eq_true, decide_eq_true_eq, site_label, Fin.lt_def] using h

private theorem adj (u v : Fin (size n p)) : (Graph (instanceOf es n p k)).Adj u v ↔
    u ≠ v ∧ link es (site u) (site v) = true := by
  change (edgeGraph (size n p) (edges es n p)).Adj u v ↔ _
  rw [edgeGraph, SimpleGraph.fromRel_adj, edge_at, edge_at, link_comm es (site v)]
  exact ⟨fun h => ⟨h.1, h.2.elim And.right And.right⟩, fun h =>
    ⟨h.1, (lt_or_gt_of_ne h.1).imp (fun l => ⟨l, h.2⟩) (fun l => ⟨l, h.2⟩)⟩⟩

private theorem distances (es : Bits) (n p k : ℕ) :
    (Graph (instanceOf es n p k)).Connected ∧
    ∀ u v : Fin (size n p), u ≠ v → (Graph (instanceOf es n p k)).dist u v =
      if link es (site u) (site v) then 1 else 2 := by
  let G := Graph (instanceOf es n p k)
  obtain ⟨z, hz⟩ := site_surj (n := n) (p := p) (a := (.C false, 0))
    (mem_sites.mpr (by simp [bound, width]))
  have hub (v : Fin (size n p)) : G.Reachable v z ∧ G.dist v z ≤ 1 := by
    by_cases h : v = z
    · subst v; exact ⟨.rfl, by simp⟩
    have ha : G.Adj v z := by
      apply (adj v z).mpr
      rw [hz, link_comm]
      refine ⟨h, ?_⟩
      rcases site v with ⟨(_ | _ | _ | _), i⟩ <;> simp [link]
    exact ⟨ha.reachable, (SimpleGraph.dist_eq_one_iff_adj.mpr ha).le⟩
  have conn : G.Connected := by
    let _ : Nonempty (Fin (size n p)) := ⟨z⟩
    exact ⟨fun u v => (hub u).1.trans (hub v).1.symm⟩
  refine ⟨conn, fun u v h => ?_⟩
  split
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr ((adj _ _).mpr ⟨h, by assumption⟩)
  · rename_i hn
    have hu := (hub u).2
    have hv := (hub v).2
    rw [SimpleGraph.dist_comm] at hv
    have hlo := conn.one_lt_dist_of_ne_of_not_adj h (fun he => hn ((adj _ _).mp he).2)
    exact le_antisymm (conn.dist_triangle.trans (Nat.add_le_add hu hv)) hlo

private def left : Site → Bool
  | (.C _, _) | (.V, _) => true
  | _ => false

private theorem wellFormed (es : Bits) (p : ℕ) (hk : k ≤ n) :
    WellFormed (instanceOf es n p k) := by
  have hn : ((sites n p).map (label n p)).Nodup := by rw [labels]; exact List.nodup_range
  have hs := List.Nodup.of_map _ hn
  have ends' {x y : ℕ} (h : (x, y) ∈ edges es n p) : x < y ∧ y < size n p := by
    obtain ⟨⟨a, b⟩, hm, eq⟩ := List.mem_map.mp h
    obtain ⟨hm, ht⟩ := List.mem_filter.mp hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    simp only [keep, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ⟨ht.1, label_lt (List.mem_product.mp hm).2⟩
  refine ⟨⟨⟨?_, ?_⟩, (distances es n p k).1, ?_, ?_⟩,
    Finset.univ.filter (fun v : Fin (size n p) => left (site v)), ?_, ?_⟩
  · apply ((hs.product hs).filter _).map_on
    intro a ha b hb he
    obtain ⟨ha₁, ha₂⟩ := List.mem_product.mp (List.mem_filter.mp ha).1
    obtain ⟨hb₁, hb₂⟩ := List.mem_product.mp (List.mem_filter.mp hb).1
    exact Prod.ext (label_inj ha₁ hb₁ (congrArg Prod.fst he))
      (label_inj ha₂ hb₂ (congrArg Prod.snd he))
  · rintro ⟨a, b⟩ h
    obtain ⟨hab, hb⟩ := ends' h
    exact ⟨hab.trans hb, hb, hab.ne, fun h' => hab.asymm (ends' h').1⟩
  · simp [width]
  · dsimp [instanceOf, size]; omega
  · intro u hu v hv h
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    refine (adj u v).mpr ⟨h, ?_⟩
    generalize site u = a at hu' ⊢
    generalize site v = b at hv' ⊢
    rcases a with ⟨(_ | _ | _ | _), i⟩ <;> rcases b with ⟨(_ | _ | _ | _), j⟩ <;>
      simp_all only [left, Bool.false_eq_true, link]
  · intro u hu v hv _ h
    simp only [Finset.mem_coe, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
      true_and] at hu hv
    have h' := ((adj u v).mp h).2
    generalize site u = a at hu h'
    generalize site v = b at hv h'
    rcases a with ⟨(_ | _ | _ | _), i⟩ <;> rcases b with ⟨(_ | _ | _ | _), j⟩ <;>
      simp [left, link] at hu hv h'

-- Only unchosen vertices need to be distinguished by their adjacencies.
private def Separates (es : Bits) (n p : ℕ) (S : Finset Site) : Prop :=
  ∀ a ∈ sites n p, ∀ b ∈ sites n p, a ∉ S → b ∉ S →
    (∀ w ∈ S, link es a w = link es b w) → a = b

private theorem feasible_iff : MetricDimensionFeasible (instanceOf es n p k) ↔
    ∃ S : Finset Site, S.card ≤ width n p + width n p + k ∧
      (∀ w ∈ S, w ∈ sites n p) ∧ Separates es n p S := by
  obtain ⟨hc, hd⟩ := distances es n p k
  constructor
  · rintro ⟨T, ht, h⟩
    refine ⟨T.image site, Finset.card_image_le.trans ht, ?_, ?_⟩
    · intro w hw
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
      exact site_mem v
    intro a ha b hb hna hnb eq
    obtain ⟨u, rfl⟩ := site_surj ha
    obtain ⟨v, rfl⟩ := site_surj hb
    by_contra hne
    obtain ⟨w, hw, hdist⟩ := h u v (fun e => hne (congrArg site e))
    have hw' := Finset.mem_image_of_mem site hw
    apply hdist
    rw [SimpleGraph.dist_comm (u := w), hd u w (by rintro rfl; contradiction),
      hd v w (by rintro rfl; contradiction), eq _ hw']
  · rintro ⟨S, hs, hvalid, h⟩
    let T := S.preimage (@site n p) site_inj.injOn
    refine ⟨T, ?_, fun u v huv => ?_⟩
    · rw [Finset.card_preimage]; exact (Finset.card_filter_le _ _).trans hs
    by_contra! he
    have hnu : site u ∉ S := fun h' => huv (hc.dist_eq_zero_iff.mp
      (by rw [← he u (Finset.mem_preimage.mpr h'), SimpleGraph.dist_self]))
    have hnv : site v ∉ S := fun h' => huv (hc.dist_eq_zero_iff.mp
      (by rw [he v (Finset.mem_preimage.mpr h'), SimpleGraph.dist_self]))
    apply huv
    apply site_inj
    apply h _ (site_mem u) _ (site_mem v) hnu hnv
    intro w hw
    obtain ⟨z, rfl⟩ := site_surj (hvalid w hw)
    have heq := he z (Finset.mem_preimage.mpr hw)
    rw [SimpleGraph.dist_comm (u := z), hd u z (by rintro rfl; contradiction),
      hd v z (by rintro rfl; contradiction)] at heq
    split_ifs at heq <;> simp_all only [Bool.not_eq_true] <;> grind

/-! ### Covers and resolving sets -/

private def Hits (es : Bits) (p : ℕ) (X : Finset ℕ) :=
  ∀ j < p, ∃ i ∈ X, i = (ends es j).1 ∨ i = (ends es j).2

private def chosen (m : ℕ) (X : Finset ℕ) : Finset Site :=
  (Finset.range m).image (Tag.C false, ·) ∪ (Finset.range m).image (Tag.D false, ·) ∪
    X.image (Tag.V, ·)

private theorem side (es : Bits) (a : Site) : left a =
    (link es a (.C false, 2) && link es a (.C false, 3)) := by
  rcases a with ⟨(_ | _ | _ | _), i⟩ <;> rw [Bool.eq_iff_iff] <;> simp [left, link] <;> omega

private theorem chosen_separates {X : Finset ℕ} (hx : Hits es p X) :
    Separates es n p (chosen (width n p) X) := by
  intro a ha b hb hna hnb eq
  have c (i : ℕ) (hi : i < width n p) := eq (.C false, i) (by simp [chosen, hi])
  have d (i : ℕ) (hi : i < width n p) := eq (.D false, i) (by simp [chosen, hi])
  have hs : left a = left b := by
    rw [side es a, side es b, c 2 (by unfold width; omega), c 3 (by unfold width; omega)]
  rw [mem_sites] at ha hb
  rcases a with ⟨(s | _ | s | s), i⟩ <;> rcases b with ⟨(t | _ | t | t), j⟩ <;>
    simp only [left, Bool.false_eq_true, Bool.true_eq_false, bound, width] at hs ha hb
  · have h := d i ha
    have h' := d j hb
    simp [chosen, ha, hb, width, link] at hna hnb h h'
    simp only [Prod.mk.injEq, Tag.C.injEq]
    constructor
    · grind
    · omega
  · have h := d 0 (by unfold width; omega)
    have h' := d (n + 2) (by unfold width; omega)
    simp [link] at h
    simp [link, h] at h'
    omega
  · have h := d 0 (by unfold width; omega)
    have h' := d (n + 2) (by unfold width; omega)
    simp [link] at h
    simp [link, h] at h'
    omega
  · have h := d (i + 1) (by unfold width; omega)
    simp [link] at h
    exact Prod.ext rfl (by dsimp; omega)
  · have h := c i ha
    have h' := c j hb
    simp [chosen, ha, hb, width, link] at hna hnb h h'
    simp only [Prod.mk.injEq, Tag.D.injEq]
    constructor
    · grind
    · omega
  · have h := c 1 (by unfold width; omega)
    have h' := c (j + 2) (by unfold width; omega)
    simp [link] at h h'; omega
  · have h := c 1 (by unfold width; omega)
    have h' := c (i + 2) (by unfold width; omega)
    simp [link] at h h'; omega
  · have h := c (i + 2) (by unfold width; omega)
    simp [link] at h
    obtain rfl : i = j := by omega
    obtain ⟨v, hv, he⟩ := hx i ha
    have h' := eq (.V, v) (by simp [chosen, hv])
    have : s = t := by simpa [link, he] using h'
    rw [this]

private theorem upper {X : Finset ℕ} (hx : Hits es p X) (hn : ∀ x ∈ X, x < n)
    (hk : X.card ≤ k) : MetricDimensionFeasible (instanceOf es n p k) := by
  refine feasible_iff.mpr ⟨chosen (width n p) X, ?_, ?_, chosen_separates hx⟩
  · apply (Finset.card_union_le _ _).trans
    refine Nat.add_le_add ((Finset.card_union_le _ _).trans ?_) (Finset.card_image_le.trans hk)
    exact Nat.add_le_add (Finset.card_image_le.trans (Finset.card_range _).le)
      (Finset.card_image_le.trans (Finset.card_range _).le)
  · intro w hw
    simp only [chosen, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hw
    rcases hw with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
    · exact mem_sites.mpr hi
    · exact mem_sites.mpr hi
    · exact mem_sites.mpr (hn _ hi)

private def paid : Site → Bool
  | (.C _, _) | (.D _, _) => true
  | _ => false

private def account : Site → Bool × ℕ
  | (.C _, i) => (false, i)
  | (_, i) => (true, i)

private theorem forced {S : Finset Site} (hs : Separates es n p S) :
    width n p + width n p ≤ (S.filter (fun w => paid w = true)).card := by
  have twin (t : Bool → Tag) (i : ℕ) (h₁ : (t false, i) ∈ sites n p)
      (h₂ : (t true, i) ∈ sites n p)
      (he : ∀ w, link es (t false, i) w = link es (t true, i) w) (hne : t false ≠ t true) :
      ∃ b, (t b, i) ∈ S := by
    by_contra! h
    exact hne (congrArg Prod.fst (hs _ h₁ _ h₂ (h _) (h _) (fun w _ => he w)))
  have hsub : (Finset.univ : Finset Bool) ×ˢ Finset.range (width n p) ⊆
      (S.filter (fun w => paid w = true)).image account := by
    rintro ⟨b, i⟩ h
    have hi := Finset.mem_range.mp (Finset.mem_product.mp h).2
    cases b
    · obtain ⟨b, hb⟩ := twin Tag.C i (mem_sites.mpr hi) (mem_sites.mpr hi)
        (by rintro ⟨(_ | _ | _ | _), j⟩ <;> rfl) (by simp)
      exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨hb, rfl⟩, rfl⟩
    · obtain ⟨b, hb⟩ := twin Tag.D i (mem_sites.mpr hi) (mem_sites.mpr hi)
        (by rintro ⟨(_ | _ | _ | _), j⟩ <;> rfl) (by simp)
      exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨hb, rfl⟩, rfl⟩
  simpa [two_mul] using (Finset.card_le_card hsub).trans Finset.card_image_le

private def charge (es : Bits) : Site → ℕ
  | (.E _, j) => (ends es j).1
  | (_, i) => i

private theorem lower (h : MetricDimensionFeasible (instanceOf es n p k)) :
    ∃ X : Finset ℕ, X.card ≤ k ∧ Hits es p X := by
  obtain ⟨S, hs, -, sep⟩ := feasible_iff.mp h
  let T := S.filter (fun w => ¬paid w)
  let X := T.image (charge es)
  have hf := forced sep
  have hsum : (S.filter (fun w => paid w = true)).card + T.card = S.card :=
    Finset.card_filter_add_card_filter_not (fun w => paid w = true)
  refine ⟨X, Finset.card_image_le.trans (by omega), fun j hj => ?_⟩
  by_contra! hne
  have absent (b : Bool) : (Tag.E b, j) ∉ S := fun hm =>
    (hne _ (Finset.mem_image_of_mem (charge es) (show (Tag.E b, j) ∈ T from
      Finset.mem_filter.mpr ⟨hm, by simp [paid]⟩))).1 rfl
  have equal : (Tag.E false, j) = (Tag.E true, j) := by
    apply sep _ (mem_sites.mpr hj) _ (mem_sites.mpr hj) (absent _) (absent _)
    rintro ⟨(_ | _ | _ | _), i⟩ hw
    · rfl
    · have hm : i ∈ X := Finset.mem_image_of_mem (charge es)
        (show (Tag.V, i) ∈ T from Finset.mem_filter.mpr ⟨hw, by simp [paid]⟩)
      simp [link, (hne i hm).1, (hne i hm).2]
    · rfl
    · rfl
  cases equal

private theorem correct {bs : Bits} (hl : bs.length = (pairs n).length) (hk : k ≤ n) :
    (∃ C : Finset (Fin n), C.card = k ∧ (toGraph n bs).IsVertexCover ↑C) ↔
      metricDimensionSplitGraphsDec (bitEncode (target (bitEncode (edgesOfBits n bs)) n k)) =
        true := by
  simp only [metricDimensionSplitGraphsDec, bitDecode_bitEncode, decide_eq_true_eq,
    target, count_encode, wellFormed _ _ hk, true_and]
  let l := edgesOfBits n bs
  constructor
  · rintro ⟨C, hC, hc⟩
    apply upper (X := C.image Fin.val) _ _ (Finset.card_image_le.trans hC.le)
    · intro j hj
      rw [ends_encode l hj]
      have hm := List.getElem_mem (l := l) hj
      obtain ⟨hij, hjn⟩ := edge_increasing hm
      let a : Fin n := ⟨l[j].1, hij.trans hjn⟩
      let b : Fin n := ⟨l[j].2, hjn⟩
      have hadj : (toGraph n bs).Adj a b :=
        ⟨fun h => hij.ne (congrArg Fin.val h), (mem_edges hl hij hjn).mp hm⟩
      rcases hc hadj with ha | hb
      · exact ⟨_, Finset.mem_image_of_mem Fin.val ha, .inl rfl⟩
      · exact ⟨_, Finset.mem_image_of_mem Fin.val hb, .inr rfl⟩
    · intro i hi
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
      exact a.isLt
  · intro h
    obtain ⟨X, hX, hit⟩ := lower h
    let Y := X.preimage (Fin.val : Fin n → ℕ) Fin.val_injective.injOn
    have hY : Y.card ≤ k := by
      rw [Finset.card_preimage]; exact (Finset.card_filter_le _ _).trans hX
    obtain ⟨C, hsub, hC⟩ := Finset.exists_superset_card_eq hY (by simpa using hk)
    have cover (a b : Fin n) (hab : a.val < b.val) (he : adjBits n bs a b = true) :
        a ∈ C ∨ b ∈ C := by
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp ((mem_edges hl hab b.isLt).mpr he)
      obtain ⟨i, hi, he'⟩ := hit j hj
      rw [ends_encode _ hj, heq] at he'
      rcases he' with rfl | rfl
      · exact .inl (hsub (Finset.mem_preimage.mpr hi))
      · exact .inr (hsub (Finset.mem_preimage.mpr hi))
    refine ⟨C, hC, fun a b hab => ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab.1) with hlt | hlt
    · exact cover a b hlt hab.2
    · exact (cover b a hlt hab.symm.2).symm

/-! ### Enumerating the graph in polynomial time -/

-- A unary counter can be used as a loop bound or converted to a binary vertex label.
private def Unary (f : Bits → ℕ) := ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ x, (g x).length = f x

private theorem unary {g : Bits → Bits} (hg : IsPolyTime g) : Unary fun x => (g x).length :=
  ⟨g, hg, fun _ => rfl⟩

private theorem fixed (n : ℕ) : Unary fun _ => n :=
  ⟨_, polyConst (List.replicate n false), fun _ => List.length_replicate⟩

private theorem Unary.add {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) :
    Unary fun x => f x + g x := by
  obtain ⟨_, ha, ea⟩ := hf
  obtain ⟨_, hb, eb⟩ := hg
  exact ⟨_, polyAppend ha hb, by simp [ea, eb]⟩

private theorem Unary.enc {f : Bits → ℕ} (hf : Unary f) : IsPolyTime fun x => encodeNat (f x) := by
  obtain ⟨_, ha, ea⟩ := hf
  simpa only [Function.comp_def, ea] using ha.comp polyLength

private theorem Unary.eq {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) :
    IsPolyTime fun x => decide (f x = g x) := by
  simpa only [decode_encodeNat] using polyNatEq hf.enc hg.enc

private theorem Unary.visit {n : Bits → ℕ} (hn : Unary n) (f : Bits → ℕ → Bits)
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length) :
    IsPolyTime fun x => (List.range (n x)).flatMap (f x) := by
  obtain ⟨g, hg, eg⟩ := hn
  simpa only [eg, id_eq] using polyRange (f := f) hf ⟨Turing.idComputableInPolyTime bitEncode⟩ hg

private theorem polyVisit {n p : Bits → Bits} (hn : IsPolyTime n) (hp : IsPolyTime p)
    (f : Bits → Site → Bits)
    (hf : ∀ t : Tag, IsPolyTime fun s => f (firstFrame s) (t, (afterFrame s).length)) :
    IsPolyTime fun x => (sites (n x).length (p x).length).flatMap (f x) := by
  have hm := ((unary hn).add (unary hp)).add (fixed 4)
  have part (t : Tag) {g : Bits → ℕ} (h : Unary g) :=
    h.visit (fun x i => f x (t, i)) (hf t)
  simp only [sites, List.flatMap_append, List.flatMap_map]
  exact polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend
    (part (.C false) hm) (part (.C true) hm)) (part .V (unary hn))) (part (.D false) hm))
    (part (.D true) hm)) (part (.E false) (unary hp))) (part (.E true) (unary hp))

private theorem polyOffset {n p : Bits → ℕ} (hn : Unary n) (hp : Unary p) (t : Tag) :
    Unary fun x => offset (n x) (p x) t := by
  have hm := (hn.add hp).add (fixed 4)
  have hv := hm.add hm
  have hd := hv.add hn
  have he := (hd.add hm).add hm
  rcases t with (_ | _) | _ | (_ | _) | (_ | _)
  · exact fixed 0
  · exact hm
  · exact hv
  · exact hd
  · exact hd.add hm
  · exact he
  · exact he.add hp

private theorem polyIncidence {e i j : Bits → Bits} (he : IsPolyTime e) (hi : IsPolyTime i)
    (hj : IsPolyTime j) (b : Bool) : IsPolyTime fun x =>
      b && decide ((i x).length = (ends (e x) (j x).length).1 ∨
        (i x).length = (ends (e x) (j x).length).2) := by
  have h := polyFrameAt (hj.comp polyLength) he
  have ha := polyNatEq (hi.comp polyLength) (h.comp polyFirstFrame)
  have hb := polyNatEq (hi.comp polyLength) (h.comp polyAfterFrame)
  have hc : IsPolyTime fun _ : Bits => b := polyHead (polyConst [b])
  convert combine Bool.and hc (combine Bool.or ha hb) using 2 with x
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Function.comp_apply,
    decode_encodeNat, and_congr_right_iff]
  exact fun _ => Iff.rfl

private theorem polyLink {e i j : Bits → Bits} (he : IsPolyTime e) (hi : IsPolyTime i)
    (hj : IsPolyTime j) (t u : Tag) :
    IsPolyTime fun x => link (e x) (t, (i x).length) (u, (j x).length) := by
  have a := unary hi
  have b := unary hj
  have one {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) : IsPolyTime fun x =>
      decide (f x = 0 ∨ f x = g x) := by
    simpa only [Bool.decide_or] using combine Bool.or (hf.eq (fixed 0)) (hf.eq hg)
  have two {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) : IsPolyTime fun x =>
      decide (f x = 0 ∨ f x = 1 ∨ f x = g x + 2) := by
    simpa only [Bool.decide_or] using combine Bool.or (hf.eq (fixed 0))
      (combine Bool.or (hf.eq (fixed 1)) (hf.eq (hg.add (fixed 2))))
  have const (c : Bool) : IsPolyTime fun _ : Bits => c := polyHead (polyConst [c])
  cases t <;> cases u <;> first
    | exact const true
    | exact const false
    | exact one a b
    | exact one b a
    | exact one b (a.add (fixed 1))
    | exact one a (b.add (fixed 1))
    | exact two a b
    | exact two b a
    | exact polyIncidence he hi hj _
    | exact polyIncidence he hj hi _

private def emit (es : Bits) (n p : ℕ) (a b : Site) :=
  if keep es n p (a, b) then delimit (bitEncode (label n p a, label n p b)) else []

private theorem polyEmit {e n p i j : Bits → Bits} (he : IsPolyTime e) (hn : IsPolyTime n)
    (hp : IsPolyTime p) (hi : IsPolyTime i) (hj : IsPolyTime j) (t u : Tag) :
    IsPolyTime fun x => emit (e x) (n x).length (p x).length
      (t, (i x).length) (u, (j x).length) := by
  have ha := ((polyOffset (unary hn) (unary hp) t).add (unary hi)).enc
  have hb := ((polyOffset (unary hn) (unary hp) u).add (unary hj)).enc
  have hlt := polyNatLt ha hb
  simp only [decode_encodeNat] at hlt
  exact polyIte (combine Bool.and hlt (polyLink he hi hj t u))
    ((polyPack ha hb).comp polyDelimit) (polyConst [])

private theorem polyEdges {e n p : Bits → Bits} (he : IsPolyTime e) (hn : IsPolyTime n)
    (hp : IsPolyTime p) :
    IsPolyTime fun x => bitEncode (edges (e x) (n x).length (p x).length) := by
  have enc (z : Bits) (l r : ℕ) : bitEncode (edges z l r) =
      (sites l r).flatMap fun a => (sites l r).flatMap (emit z l r a) :=
    ZeroForcingNumber.encodeGraphEdges (sites l r) (keep z l r) (label l r)
  simp only [enc]
  apply polyVisit hn hp (fun x a => (sites (n x).length (p x).length).flatMap
    (emit (e x) (n x).length (p x).length a))
  intro t
  apply polyVisit (polyFirstFrame.comp hn) (polyFirstFrame.comp hp) (fun s =>
    emit (e (firstFrame s)) (n (firstFrame s)).length (p (firstFrame s)).length
      (t, (afterFrame s).length))
  intro u
  have h := polyFirstFrame.comp polyFirstFrame
  exact polyEmit (h.comp he) (h.comp hn) (h.comp hp) (polyFirstFrame.comp polyAfterFrame)
    polyAfterFrame t u

private theorem polyTarget {e n k : Bits → Bits} (he : IsPolyTime e) (hn : IsPolyTime n)
    (hk : IsPolyTime k) :
    IsPolyTime fun x => bitEncode (target (e x) (n x).length (k x).length) := by
  have hp : IsPolyTime fun x => frameMarks (e x) := he.comp (polyScan _ _ _)
  have hm := ((unary hn).add (unary hp)).add (fixed 4)
  have h := (hm.add hm).add (unary hn)
  have hs := ((((h.add hm).add hm).add (unary hp)).add (unary hp)).enc
  exact polyPack hs (polyPack (polyEdges he hn hp) ((hm.add hm).add (unary hk)).enc)

/-- **SAT reduces to METRIC DIMENSION for split graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT61]; Epstein, Levin and
Woeginger (2015). -/
public theorem satDec_polyManyOneRed_metricDimensionSplitGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec metricDimensionSplitGraphsDec :=
  ZeroForcingNumber.satDec_of_vertexCover target rfl polyTarget correct

end MetaMathlibExt.Complexity.NPComplete.MetricDimensionSplitGraphs
