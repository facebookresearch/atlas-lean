/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# EDGE PARTITION INTO TRIANGLES belongs to NP

A certificate is a list `C` of triples of vertices, one for each pair of the edge list `E` of an
instance `(n, E)` and in the same order: the `k`-th triple lists the vertices of a triangle that
contains the `k`-th edge. The check `check i C` asks that the instance is well formed (no repeated
pair, endpoints below `n`, no loop, no pair listed in both orders), that each triple lists both
endpoints of its edge, that for each entry `x` of a triple some pair of `E` has both endpoints
among the entries of the triple and neither endpoint equal to `x` (so that, as `E` has no loop,
the other two entries are joined by an edge), and that a triple two of whose entries, at
different positions, are entries of a second triple has all its entries among those of the
second. The triangles of the partition are the sets of entries of the triples: an edge lies in
the triangle of its own triple, and a triangle of the partition that contains both endpoints of
the edge has the same entries.

* `check_sound`, `check_complete`: a list that passes the check gives a well-formed instance whose
  edges are partitioned by triangles, and a well-formed instance whose edges are partitioned by
  triangles passes a list of `|E|` triples with entries below `n`, which has at most
  `16 (|x| + 1)²` bits on an encoding `x` of the instance (`length_bitEncode_le`).
* `checkRaw`: the check on raw bit strings, read with the loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`, whose numbers need not be canonical. A pair
  repeated in `E` may be written in two ways, so `nodupRaw` asks both that the frames of `E` are
  distinct bit strings (`Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`) and that two
  frames that decode to the same pair are the same bit string. `checkRaw_eq` relates `checkRaw` to
  `check`, and `polyCheckRaw` shows that it is polynomial-time.
* `edgePartitionIntoTriangles_mem_NP`: EDGE PARTITION INTO TRIANGLES belongs to NP.

The layout (a decoded check, its raw form read with `FrameLoop`, `checkRaw_eq`, the
polynomial-time proof, the certificate bound and the final assembly) follows
`ConjunctiveBooleanQueryMemNP`; the multiplicity check on the raw frames of an edge list, run
through `StreamScan.polyPair`, follows `MinimumEquivalentDigraphMemNP`. `nodupRaw` tests two
frames for equality with the multiplicity check on the two of them, as the raw check of
`KAnonymityMemNP` also does. The generic verifier is adapted from `ConjunctiveBooleanQueryMemNP`
(see its section).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTriangles

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)

/-- `⌞p⌟` is the number that the raw bit string `p` decodes to, canonical or not. -/
local notation "⌞" p "⌟" => decodeNat p

/-! ### The check on decoded instances -/

/-- `x` is one of the three entries of the triple `t`. -/
private def onTri (x : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  decide (x = t.1) || decide (x = t.2.1) || decide (x = t.2.2)

/-- Some pair of `E` has both endpoints among the entries of `t`, and neither endpoint is `x`. -/
private def opposite (E : List (ℕ × ℕ)) (t : ℕ × ℕ × ℕ) (x : ℕ) : Bool :=
  E.any fun f => onTri f.1 t && onTri f.2 t && !decide (f.1 = x) && !decide (f.2 = x)

/-- Two entries of `t`, at different positions, are entries of `t'`. -/
private def twoOn (t t' : ℕ × ℕ × ℕ) : Bool :=
  onTri t.1 t' && onTri t.2.1 t' || onTri t.1 t' && onTri t.2.2 t' ||
    onTri t.2.1 t' && onTri t.2.2 t'

/-- Each entry of `t` is an entry of `t'`. -/
private def allOn (t t' : ℕ × ℕ × ℕ) : Bool :=
  onTri t.1 t' && onTri t.2.1 t' && onTri t.2.2 t'

/-- The check of a list of triples `C` against a decoded instance `(n, E)`. -/
private def check (i : EdgePartitionIntoTrianglesInstance) (C : List (ℕ × ℕ × ℕ)) : Bool :=
  decide i.2.Nodup &&
    i.2.all (fun e => decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
      !i.2.any fun f => decide (f = (e.2, e.1))) &&
    (decide (i.2.length = C.length) &&
      (i.2.zip C).all fun p => onTri p.1.1 p.2 && onTri p.1.2 p.2) &&
    C.all (fun t => opposite i.2 t t.1 && opposite i.2 t t.2.1 && opposite i.2 t t.2.2) &&
    C.all fun t => C.all fun t' => !twoOn t t' || allOn t t'

private theorem onTri_iff {x : ℕ} {t : ℕ × ℕ × ℕ} :
    onTri x t = true ↔ x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
  unfold onTri
  simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc]

private theorem opposite_iff {E : List (ℕ × ℕ)} {t : ℕ × ℕ × ℕ} {x : ℕ} :
    opposite E t x = true ↔
      ∃ f ∈ E, onTri f.1 t = true ∧ onTri f.2 t = true ∧ f.1 ≠ x ∧ f.2 ≠ x := by
  simp only [opposite, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, and_assoc]

-- If two different numbers are entries of both `t` and `t'`, then two entries of `t`, at
-- different positions, are entries of `t'`.
private theorem twoOn_of {x y : ℕ} {t t' : ℕ × ℕ × ℕ} (hxy : x ≠ y) (hx : onTri x t = true)
    (hy : onTri y t = true) (hx' : onTri x t' = true) (hy' : onTri y t' = true) :
    twoOn t t' = true := by
  rw [onTri_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | simp only [twoOn, hx', hy', Bool.true_and, Bool.and_true, Bool.true_or, Bool.or_true]

-- In a list of pairs without loops, a pair opposite the entry `x` of `t`, whose other entries are
-- among `u` and `v`, joins `u` and `v`.
private theorem joins_of_opposite {E : List (ℕ × ℕ)} {t : ℕ × ℕ × ℕ} {x u v : ℕ}
    (hE : ∀ f ∈ E, f.1 ≠ f.2) (huv : ∀ w, onTri w t = true → w ≠ x → w = u ∨ w = v)
    (h : opposite E t x = true) : u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E) := by
  obtain ⟨⟨f₁, f₂⟩, hf, h₁, h₂, h₁x, h₂x⟩ := opposite_iff.mp h
  have hne := hE _ hf
  dsimp only at hne h₁ h₂ h₁x h₂x
  rcases huv _ h₁ h₁x with rfl | rfl <;> rcases huv _ h₂ h₂x with rfl | rfl
  · exact absurd rfl hne
  · exact ⟨hne, Or.inl hf⟩
  · exact ⟨Ne.symm hne, Or.inr hf⟩
  · exact absurd rfl hne

private theorem onTri_of_allOn {x : ℕ} {t t' : ℕ × ℕ × ℕ} (h : allOn t t' = true)
    (hx : onTri x t = true) : onTri x t' = true := by
  simp only [allOn, Bool.and_eq_true] at h
  rw [onTri_iff] at hx
  rcases hx with rfl | rfl | rfl
  exacts [h.1.1, h.1.2, h.2]

/-- **Soundness.** A list of triples that passes the check gives a well-formed instance whose
edges are partitioned by triangles, the sets of entries of the triples. -/
private theorem check_sound {i : EdgePartitionIntoTrianglesInstance} {C : List (ℕ × ℕ × ℕ)}
    (h : check i C = true) : WellFormed i ∧ EdgePartitionIntoTrianglesFeasible i := by
  classical
  obtain ⟨n, E⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hnd, hE⟩, hlen, hcov⟩, htri⟩, hsh⟩ := h
  have hwf : WellFormed (n, E) := by
    refine ⟨hnd, fun e he => ?_⟩
    have h₁ := hE e he
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      List.any_eq_false] at h₁
    exact ⟨h₁.1.1.1, h₁.1.1.2, h₁.1.2, fun hm => h₁.2 _ hm rfl⟩
  -- The vertices of the graph that are entries of a triple.
  let vs : ℕ × ℕ × ℕ → Finset (Fin n) := fun c => Finset.univ.filter fun x => onTri x c = true
  have hvs : ∀ c x, x ∈ vs c ↔ onTri x c = true := by
    intro c x
    simp [vs]
  have hclique : ∀ c ∈ C, (Graph (n, E)).IsNClique 3 (vs c) := by
    rintro ⟨a, b, d⟩ hc
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := htri _ hc
    have hloop : ∀ f ∈ E, f.1 ≠ f.2 := fun f hf => (hwf.2 f hf).2.2.1
    have hout : ∀ x w y z : ℕ, w = x ∨ w = y ∨ w = z → w ≠ x → w = y ∨ w = z := by
      intro x w y z hw hwx
      rcases hw with hw | hw
      · exact absurd hw hwx
      · exact hw
    have hrot : ∀ x w y z : ℕ, w = y ∨ w = x ∨ w = z → w = x ∨ w = y ∨ w = z := by
      intro x w y z hw
      rcases hw with hw | hw | hw
      exacts [Or.inr (Or.inl hw), Or.inl hw, Or.inr (Or.inr hw)]
    obtain ⟨hbd, hbd'⟩ := joins_of_opposite hloop
      (fun w hw => hout a w b d (onTri_iff.mp hw)) h₁
    obtain ⟨had, had'⟩ := joins_of_opposite hloop
      (fun w hw => hout b w a d (hrot b w a d (onTri_iff.mp hw))) h₂
    obtain ⟨hab, hab'⟩ := joins_of_opposite hloop
      (fun w hw hwd => by
        rcases onTri_iff.mp hw with hw | hw | hw
        exacts [Or.inl hw, Or.inr hw, absurd hw hwd]) h₃
    have hlt : ∀ x y, (x, y) ∈ E ∨ (y, x) ∈ E → x < n ∧ y < n := by
      rintro x y (h | h)
      · exact ⟨(hwf.2 _ h).1, (hwf.2 _ h).2.1⟩
      · exact ⟨(hwf.2 _ h).2.1, (hwf.2 _ h).1⟩
    have ha := (hlt _ _ hab').1
    have hb := (hlt _ _ hab').2
    have hd := (hlt _ _ had').2
    have heq : vs (a, b, d) = {⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩} := by
      ext x
      rw [hvs, onTri_iff]
      simp [Fin.ext_iff]
    refine (SimpleGraph.isNClique_iff _).2 ⟨fun x hx y hy hxy => ?_, ?_⟩
    · rw [Finset.mem_coe, hvs, onTri_iff] at hx hy
      have hne : (x : ℕ) ≠ y := fun h => hxy (Fin.ext h)
      refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨hxy, ?_⟩
      dsimp only at hx hy
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at hne ⊢ <;>
        first
        | exact absurd rfl hne
        | exact hab'
        | exact hab'.symm
        | exact had'
        | exact had'.symm
        | exact hbd'
        | exact hbd'.symm
    · rw [heq]
      exact Finset.card_eq_three.2 ⟨_, _, _, fun h => hab (congrArg Fin.val h),
        fun h => had (congrArg Fin.val h), fun h => hbd (congrArg Fin.val h), rfl⟩
  -- Each pair of `E` has a triple that lists both its endpoints.
  have hcov' : ∀ p ∈ E, ∃ c ∈ C, onTri p.1 c = true ∧ onTri p.2 c = true := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hk' : k < C.length := hlen ▸ hk
    have hz : (E[k], C[k]) ∈ E.zip C :=
      List.mem_iff_getElem.mpr ⟨k, by simp [hk, hk'], by simp⟩
    exact ⟨C[k], List.getElem_mem hk', hcov _ hz⟩
  refine ⟨hwf, (C.map vs).toFinset, fun t ht => ?_, fun u v huv => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    exact hclique c hc
  · obtain ⟨hne, hin⟩ := (SimpleGraph.fromRel_adj _ _ _).1 huv
    have hval : (u : ℕ) ≠ v := fun h => hne (Fin.ext h)
    obtain ⟨c, hc, hu, hv⟩ : ∃ c ∈ C, onTri u c = true ∧ onTri v c = true := by
      rcases hin with h | h
      · exact hcov' _ h
      · obtain ⟨c, hc, h₁, h₂⟩ := hcov' _ h
        exact ⟨c, hc, h₂, h₁⟩
    refine ⟨vs c, ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩), (hvs c u).2 hu,
      (hvs c v).2 hv⟩, ?_⟩
    rintro t ⟨ht, hut, hvt⟩
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    rw [hvs] at hut hvt
    have h₁ := hsh c' hc' c hc
    have h₂ := hsh c hc c' hc'
    rw [twoOn_of hval hut hvt hu hv] at h₁
    rw [twoOn_of hval hu hv hut hvt] at h₂
    simp only [Bool.not_true, Bool.false_or] at h₁ h₂
    ext x
    rw [hvs, hvs]
    exact ⟨onTri_of_allOn h₁, onTri_of_allOn h₂⟩

/-- **Completeness.** A well-formed instance `(n, E)` whose edges are partitioned by triangles
passes some list of triples that has one triple for each pair of `E` and all its entries below
`n`. -/
private theorem check_complete {i : EdgePartitionIntoTrianglesInstance} (hw : WellFormed i)
    (hf : EdgePartitionIntoTrianglesFeasible i) :
    ∃ C : List (ℕ × ℕ × ℕ), check i C = true ∧ C.length = i.2.length ∧
      ∀ t ∈ C, t.1 < i.1 ∧ t.2.1 < i.1 ∧ t.2.2 < i.1 := by
  classical
  obtain ⟨n, E⟩ := i
  obtain ⟨hnd, hE⟩ := hw
  obtain ⟨T, hT, hcov⟩ := hf
  have hmem : ∀ x y z a : Fin n, a ∈ ({x, y, z} : Finset (Fin n)) ↔
      onTri a ((x : ℕ), (y : ℕ), (z : ℕ)) = true := by
    intro x y z a
    simp [onTri_iff, Fin.ext_iff]
  -- Each pair of `E` gets the three vertices, in some order, of the triangle containing it.
  have key : ∀ e : ℕ × ℕ, ∃ c : ℕ × ℕ × ℕ, e ∈ E → ∃ x y z : Fin n, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ({x, y, z} : Finset (Fin n)) ∈ T ∧ c = ((x : ℕ), (y : ℕ), (z : ℕ)) ∧
      onTri e.1 c = true ∧ onTri e.2 c = true := by
    intro e
    by_cases he : e ∈ E
    · obtain ⟨h₁, h₂, h₁₂, -⟩ := hE e he
      have hadj : (Graph (n, E)).Adj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ :=
        (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => h₁₂ (congrArg Fin.val h), Or.inl he⟩
      obtain ⟨t, ⟨ht, hut, hvt⟩, -⟩ := hcov _ _ hadj
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp (hT _ ht).card_eq
      exact ⟨_, fun _ => ⟨x, y, z, hxy, hxz, hyz, ht, rfl, (hmem x y z _).1 hut,
        (hmem x y z _).1 hvt⟩⟩
    · exact ⟨(0, 0, 0), fun h => absurd h he⟩
  choose f hf using key
  refine ⟨E.map f, ?_, List.length_map _, fun t ht => ?_⟩
  · have hzip : E.zip (E.map f) = E.map fun e => (e, f e) := List.map_prod_left_eq_zip.symm
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, hzip,
      List.length_map, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine ⟨⟨⟨⟨hnd, fun e he => ?_⟩, trivial, fun e he => ?_⟩, fun e he => ?_⟩,
      fun e he e' he' => ?_⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hE e he
      simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
        List.any_eq_false]
      exact ⟨⟨⟨h₁, h₂⟩, h₃⟩, fun g hg heq => h₄ (heq ▸ hg)⟩
    · obtain ⟨-, -, -, -, -, -, -, -, h₁, h₂⟩ := hf e he
      simp [h₁, h₂]
    · obtain ⟨x, y, z, hxy, hxz, hyz, hs, hc, -, -⟩ := hf e he
      have hcl := (hT _ hs).isClique
      -- The edge between two vertices `a`, `b` of the triangle avoids its third vertex `r`.
      have hl : ∀ a b r : Fin n, a ∈ ({x, y, z} : Finset (Fin n)) →
          b ∈ ({x, y, z} : Finset (Fin n)) → a ≠ b → r ≠ a → r ≠ b →
          opposite E ((x : ℕ), (y : ℕ), (z : ℕ)) r = true := by
        intro a b r ha hb hab hra hrb
        have hra' : (a : ℕ) ≠ r := fun h => hra (Fin.ext h).symm
        have hrb' : (b : ℕ) ≠ r := fun h => hrb (Fin.ext h).symm
        rcases ((SimpleGraph.fromRel_adj _ _ _).1 (hcl ha hb hab)).2 with h | h
        · exact opposite_iff.mpr ⟨_, h, (hmem _ _ _ _).1 ha, (hmem _ _ _ _).1 hb, hra', hrb'⟩
        · exact opposite_iff.mpr ⟨_, h, (hmem _ _ _ _).1 hb, (hmem _ _ _ _).1 ha, hrb', hra'⟩
      rw [hc]
      exact ⟨⟨hl y z x (by simp) (by simp) hyz hxy hxz, hl x z y (by simp) (by simp) hxz
        (Ne.symm hxy) hyz⟩, hl x y z (by simp) (by simp) hxy (Ne.symm hxz) (Ne.symm hyz)⟩
    · obtain ⟨x, y, z, hxy, hxz, hyz, hs, hc, -, -⟩ := hf e he
      obtain ⟨x', y', z', -, -, -, hs', hc', -, -⟩ := hf e' he'
      rw [hc, hc']
      cases htwo : twoOn ((x : ℕ), (y : ℕ), (z : ℕ)) ((x' : ℕ), (y' : ℕ), (z' : ℕ)) with
      | false => rfl
      | true =>
        -- Two different vertices of the first triangle lie on the second, so the triangles agree.
        obtain ⟨p, q, hpq, hp, hq, hp', hq'⟩ : ∃ p q : Fin n, p ≠ q ∧
            p ∈ ({x, y, z} : Finset (Fin n)) ∧ q ∈ ({x, y, z} : Finset (Fin n)) ∧
            p ∈ ({x', y', z'} : Finset (Fin n)) ∧ q ∈ ({x', y', z'} : Finset (Fin n)) := by
          simp only [twoOn, Bool.or_eq_true, Bool.and_eq_true] at htwo
          rcases htwo with (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) | ⟨h₁, h₂⟩
          · exact ⟨x, y, hxy, by simp, by simp, (hmem _ _ _ _).2 h₁, (hmem _ _ _ _).2 h₂⟩
          · exact ⟨x, z, hxz, by simp, by simp, (hmem _ _ _ _).2 h₁, (hmem _ _ _ _).2 h₂⟩
          · exact ⟨y, z, hyz, by simp, by simp, (hmem _ _ _ _).2 h₁, (hmem _ _ _ _).2 h₂⟩
        have hss := (hcov p q ((hT _ hs).isClique hp hq hpq)).unique ⟨hs, hp, hq⟩
          ⟨hs', hp', hq'⟩
        simp only [Bool.not_true, Bool.false_or, allOn, Bool.and_eq_true]
        refine ⟨⟨(hmem _ _ _ _).1 ?_, (hmem _ _ _ _).1 ?_⟩, (hmem _ _ _ _).1 ?_⟩ <;>
          rw [← hss] <;> simp
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    obtain ⟨x, y, z, -, -, -, -, hc, -, -⟩ := hf e he
    rw [hc]
    exact ⟨x.2, y.2, z.2⟩

/-! ### The check on raw bit strings -/

/-- No pair is repeated in the raw edge list `E`: its frames are distinct bit strings, and two of
its frames that decode to the same pair are the same bit string. -/
private def nodupRaw (E : List Bool) : Bool :=
  countCheck false E [true, true] &&
    allF (fun E e => allF (fun e f => countCheck true (delimit e ++ delimit f) [true, true] ||
      !(decide (⌞firstFrame f⌟ = ⌞firstFrame e⌟) &&
        decide (⌞afterFrame f⌟ = ⌞afterFrame e⌟))) e E) E E

-- A pair `e` of the instance `c = delimit N ++ E`: endpoints below `N`, no loop, and its reverse
-- is no frame of `E`.
private def edgeRaw (c e : List Bool) : Bool :=
  decide (⌞firstFrame e⌟ < ⌞firstFrame c⌟) &&
    decide (⌞afterFrame e⌟ < ⌞firstFrame c⌟) &&
    !decide (⌞firstFrame e⌟ = ⌞afterFrame e⌟) &&
    !anyF (fun e f => decide (⌞firstFrame f⌟ = ⌞afterFrame e⌟) &&
      decide (⌞afterFrame f⌟ = ⌞firstFrame e⌟)) e (afterFrame c)

-- The number `x` is an entry of the raw triple `t`.
private def onTriRaw (x t : List Bool) : Bool :=
  decide (⌞x⌟ = ⌞firstFrame t⌟) || decide (⌞x⌟ = ⌞firstFrame (afterFrame t)⌟) ||
    decide (⌞x⌟ = ⌞afterFrame (afterFrame t)⌟)

-- Some frame of `E` has both endpoints among the entries of the raw triple `t`, and neither
-- endpoint is the number `x`, read on `c = delimit x ++ t`.
private def oppositeRaw (E c : List Bool) : Bool :=
  anyF (fun c f => onTriRaw (firstFrame f) (afterFrame c) &&
    onTriRaw (afterFrame f) (afterFrame c) && !decide (⌞firstFrame f⌟ = ⌞firstFrame c⌟) &&
    !decide (⌞afterFrame f⌟ = ⌞firstFrame c⌟)) c E

-- For each entry of the raw triple `t`, some frame of `E` is opposite it.
private def triRaw (E t : List Bool) : Bool :=
  oppositeRaw E (delimit (firstFrame t) ++ t) &&
    oppositeRaw E (delimit (firstFrame (afterFrame t)) ++ t) &&
    oppositeRaw E (delimit (afterFrame (afterFrame t)) ++ t)

-- If two entries of `t`, at different positions, are entries of `t'`, all entries of `t` are.
private def shareRaw (t t' : List Bool) : Bool :=
  !(onTriRaw (firstFrame t) t' && onTriRaw (firstFrame (afterFrame t)) t' ||
      onTriRaw (firstFrame t) t' && onTriRaw (afterFrame (afterFrame t)) t' ||
      onTriRaw (firstFrame (afterFrame t)) t' && onTriRaw (afterFrame (afterFrame t)) t') ||
    onTriRaw (firstFrame t) t' && onTriRaw (firstFrame (afterFrame t)) t' &&
      onTriRaw (afterFrame (afterFrame t)) t'

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  nodupRaw (afterFrame x) && allF edgeRaw x (afterFrame x) &&
    all2 (fun _ e t => onTriRaw (firstFrame e) t && onTriRaw (afterFrame e) t) []
      (afterFrame x) w &&
    allF triRaw (afterFrame x) w &&
    allF (fun C t => allF shareRaw t C) w w

/-! ### The raw check reads the decoded instance -/

-- Both frames of `delimit a ++ delimit b` occur twice exactly when `a = b`.
private theorem countCheck_two (a b : List Bool) :
    countCheck true (delimit a ++ delimit b) [true, true] = decide (a = b) := by
  have hb : undelimitBlocks (delimit a ++ delimit b) = some [a, b] := by
    simpa using undelimitBlocks_flatten_delimit [a, b]
  by_cases h : a = b
  · subst h
    simp [countCheck, hb]
  · simp [countCheck, hb, h, Ne.symm h, List.count_cons]

private theorem nodupRaw_eq {E : List Bool} {es : List (ℕ × ℕ)} (h : bitDecode E = some es) :
    nodupRaw E = decide es.Nodup := by
  -- The frames of `E` and the pairs they decode to, as in the private `blocks_of_decode` of
  -- `FrameLoop.lean`.
  change (undelimitBlocks E).bind (List.mapM bitDecode) = some es at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hfa := List.mapM_eq_some_iff_forall₂.mp hm
  have hes : es = bs.map fun b => (⌞firstFrame b⌟, ⌞afterFrame b⌟) := by
    clear hb hm h
    induction hfa with
    | nil => rfl
    | @cons b a bs es hba _ ih =>
      obtain ⟨h₁, h₂⟩ := decode_pair_fields (a := a.1) (b := a.2) hba
      rw [List.map_cons, ← ih, (Option.some.inj h₁ : ⌞firstFrame b⌟ = a.1),
        (Option.some.inj h₂ : ⌞afterFrame b⌟ = a.2)]
  subst hes
  simp only [nodupRaw, countCheck_two]
  simp only [countCheck, allF, hb]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [Bool.and_eq_true, List.all_eq_true, beq_false, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_false_iff,
    List.length_cons, List.length_nil]
  constructor
  · rintro ⟨hc, hinj⟩
    have hnd : bs.Nodup := List.nodup_iff_count_le_one.2 fun s => by
      by_cases hs : s ∈ bs
      · have := hc s hs
        omega
      · simp [List.count_eq_zero_of_not_mem hs]
    refine (List.nodup_map_iff_inj_on hnd).2 fun a ha b hb hab => ?_
    simp only [Prod.mk.injEq] at hab
    rcases hinj a ha b hb with h | h | h
    · exact h
    · exact absurd hab.1.symm h
    · exact absurd hab.2.symm h
  · intro hnd
    have hbs := hnd.of_map
    refine ⟨fun s _ => ?_, fun a ha b hb => ?_⟩
    · have := List.nodup_iff_count_le_one.1 hbs s
      omega
    · by_cases hab : a = b
      · exact Or.inl hab
      · right
        by_contra hcon
        simp only [not_or, not_not] at hcon
        exact hab (List.inj_on_of_nodup_map hnd ha hb (by
          simp only [Prod.mk.injEq]
          exact ⟨hcon.1.symm, hcon.2.symm⟩))

private theorem edgeRaw_eq {x e : List Bool} {i : EdgePartitionIntoTrianglesInstance}
    {p : ℕ × ℕ} (hx : bitDecode x = some i) (he : bitDecode e = some p) :
    edgeRaw x e = (decide (p.1 < i.1) && decide (p.2 < i.1) && !decide (p.1 = p.2) &&
      !i.2.any fun f => decide (f = (p.2, p.1))) := by
  obtain ⟨n, E⟩ := i
  obtain ⟨a, b⟩ := p
  obtain ⟨hn, hE⟩ := decode_pair_fields hx
  obtain ⟨ha, hb⟩ := decode_pair_fields he
  have en : ⌞firstFrame x⌟ = n := Option.some.inj hn
  have ea : ⌞firstFrame e⌟ = a := Option.some.inj ha
  have eb : ⌞afterFrame e⌟ = b := Option.some.inj hb
  simp only [edgeRaw, en, ea, eb]
  rw [anyF_decode hE (Q := fun f => decide (f = (b, a)))]
  intro f q hf
  obtain ⟨hf₁, hf₂⟩ := decode_pair_fields (a := q.1) (b := q.2) hf
  rw [(Option.some.inj hf₁ : ⌞firstFrame f⌟ = q.1),
    (Option.some.inj hf₂ : ⌞afterFrame f⌟ = q.2), ea, eb]
  simp [Prod.ext_iff]

private theorem onTriRaw_eq (a : List Bool) {t : List Bool} {c : ℕ × ℕ × ℕ}
    (ht : bitDecode t = some c) : onTriRaw a t = onTri (⌞a⌟) c := by
  obtain ⟨c₁, c₂, c₃⟩ := c
  obtain ⟨h₁, h₂₃⟩ := decode_pair_fields ht
  obtain ⟨h₂, h₃⟩ := decode_pair_fields h₂₃
  rw [onTriRaw, onTri, (Option.some.inj h₁ : ⌞firstFrame t⌟ = c₁),
    (Option.some.inj h₂ : ⌞firstFrame (afterFrame t)⌟ = c₂),
    (Option.some.inj h₃ : ⌞afterFrame (afterFrame t)⌟ = c₃)]

private theorem oppositeRaw_eq {E t : List Bool} {es : List (ℕ × ℕ)} {c : ℕ × ℕ × ℕ}
    (hE : bitDecode E = some es) (ht : bitDecode t = some c) (x : List Bool) :
    oppositeRaw E (delimit x ++ t) = opposite es c ⌞x⌟ := by
  rw [oppositeRaw, opposite, anyF_decode hE]
  intro f q hf
  obtain ⟨hf₁, hf₂⟩ := decode_pair_fields (a := q.1) (b := q.2) hf
  rw [firstFrame_delimit, afterFrame_delimit, onTriRaw_eq _ ht, onTriRaw_eq _ ht,
    (Option.some.inj hf₁ : ⌞firstFrame f⌟ = q.1), (Option.some.inj hf₂ : ⌞afterFrame f⌟ = q.2)]

private theorem triRaw_eq {E t : List Bool} {es : List (ℕ × ℕ)} {c : ℕ × ℕ × ℕ}
    (hE : bitDecode E = some es) (ht : bitDecode t = some c) :
    triRaw E t = (opposite es c c.1 && opposite es c c.2.1 && opposite es c c.2.2) := by
  obtain ⟨c₁, c₂, c₃⟩ := c
  obtain ⟨h₁, h₂₃⟩ := decode_pair_fields ht
  obtain ⟨h₂, h₃⟩ := decode_pair_fields h₂₃
  rw [triRaw, oppositeRaw_eq hE ht, oppositeRaw_eq hE ht, oppositeRaw_eq hE ht,
    (Option.some.inj h₁ : ⌞firstFrame t⌟ = c₁),
    (Option.some.inj h₂ : ⌞firstFrame (afterFrame t)⌟ = c₂),
    (Option.some.inj h₃ : ⌞afterFrame (afterFrame t)⌟ = c₃)]

private theorem shareRaw_eq {t t' : List Bool} {c c' : ℕ × ℕ × ℕ} (ht : bitDecode t = some c)
    (ht' : bitDecode t' = some c') : shareRaw t t' = (!twoOn c c' || allOn c c') := by
  obtain ⟨c₁, c₂, c₃⟩ := c
  obtain ⟨h₁, h₂₃⟩ := decode_pair_fields ht
  obtain ⟨h₂, h₃⟩ := decode_pair_fields h₂₃
  rw [shareRaw, onTriRaw_eq _ ht', onTriRaw_eq _ ht', onTriRaw_eq _ ht',
    (Option.some.inj h₁ : ⌞firstFrame t⌟ = c₁),
    (Option.some.inj h₂ : ⌞firstFrame (afterFrame t)⌟ = c₂),
    (Option.some.inj h₃ : ⌞afterFrame (afterFrame t)⌟ = c₃)]
  rfl

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : EdgePartitionIntoTrianglesInstance}
    {C : List (ℕ × ℕ × ℕ)} (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    checkRaw x w = check i C := by
  have hE := (decode_pair_fields (a := i.1) (b := i.2) hx).2
  rw [checkRaw, check, nodupRaw_eq hE, allF_decode hE fun e p he => edgeRaw_eq hx he,
    all2_decode hE hw (Q := fun p c => onTri p.1 c && onTri p.2 c) fun e t p c he ht => by
      rw [onTriRaw_eq _ ht, onTriRaw_eq _ ht,
        (Option.some.inj (decode_pair_fields (a := p.1) (b := p.2) he).1 :
          ⌞firstFrame e⌟ = p.1),
        (Option.some.inj (decode_pair_fields (a := p.1) (b := p.2) he).2 :
          ⌞afterFrame e⌟ = p.2)],
    allF_decode hw fun t c ht => triRaw_eq hE ht,
    allF_decode hw (Q := fun t => C.all fun t' => !twoOn t t' || allOn t t') fun t c ht => by
      rw [allF_decode hw fun t' c' ht' => shareRaw_eq ht ht']]

/-! ### The verifier is polynomial-time -/

/-- **The raw check is polynomial-time**, on polynomial-time arguments. -/
private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hcount : ∀ (d : Bool) {Y : List Bool → List Bool}, IsPolyTime Y →
      IsPolyTime fun s => countCheck d (Y s)
        [true, true] := fun d _ hY =>
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hY
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
      (Cslib.Complexity.PolynomialEncoding.FrameCount.isPolyTime_countCheck d)
  have hD := Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit
  have hOn : ∀ {Y Z : List Bool → List Bool}, IsPolyTime Y → IsPolyTime Z →
      IsPolyTime fun s => onTriRaw (Y s) (Z s) := fun hY hZ =>
    combine Bool.or (combine Bool.or (polyNatEq hY (hZ.comp hF))
      (polyNatEq hY ((hZ.comp hA).comp hF))) (polyNatEq hY ((hZ.comp hA).comp hA))
  -- No repeated pair.
  have hSame : IsPolyTime fun s =>
      countCheck true (delimit (firstFrame s) ++ delimit (afterFrame s)) [true, true] :=
    hcount true (polyPack hF (hA.comp hD))
  have hInner : IsPolyTime fun s =>
      (countCheck true (delimit (firstFrame s) ++ delimit (afterFrame s)) [true, true] ||
      !(decide (⌞firstFrame (afterFrame s)⌟ = ⌞firstFrame (firstFrame s)⌟) &&
        decide (⌞afterFrame (afterFrame s)⌟ = ⌞afterFrame (firstFrame s)⌟))) :=
    combine Bool.or hSame (polyNotB (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF))
      (polyNatEq (hA.comp hA) (hF.comp hA))))
  have hE := hX.comp hA
  have hNodup : IsPolyTime fun s => nodupRaw (afterFrame (X s)) :=
    combine Bool.and (hcount false hE)
      (polyAllF (P := fun E e => allF (fun e f =>
        countCheck true (delimit e ++ delimit f) [true, true] ||
        !(decide (⌞firstFrame f⌟ = ⌞firstFrame e⌟) &&
          decide (⌞afterFrame f⌟ = ⌞afterFrame e⌟))) e E)
        (polyAllF (P := fun e f => countCheck true (delimit e ++ delimit f) [true, true] ||
          !(decide (⌞firstFrame f⌟ = ⌞firstFrame e⌟) &&
            decide (⌞afterFrame f⌟ = ⌞afterFrame e⌟))) hInner hA hF) hE hE)
  -- The pairs of the instance.
  have hRev : IsPolyTime fun s =>
      (decide (⌞firstFrame (afterFrame s)⌟ = ⌞afterFrame (firstFrame s)⌟) &&
        decide (⌞afterFrame (afterFrame s)⌟ = ⌞firstFrame (firstFrame s)⌟)) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA)) (polyNatEq (hA.comp hA) (hF.comp hF))
  have hEdge : IsPolyTime fun s => edgeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt (hA.comp hF) (hF.comp hF))
      (polyNatLt (hA.comp hA) (hF.comp hF))) (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA))))
      (polyNotB (polyAnyF (P := fun e f =>
        decide (⌞firstFrame f⌟ = ⌞afterFrame e⌟) &&
          decide (⌞afterFrame f⌟ = ⌞firstFrame e⌟)) hRev hA (hF.comp hA)))
  -- The triples.
  have hCov : IsPolyTime fun s => (onTriRaw (firstFrame (firstFrame (afterFrame s)))
      (afterFrame (afterFrame s)) && onTriRaw (afterFrame (firstFrame (afterFrame s)))
        (afterFrame (afterFrame s))) :=
    combine Bool.and (hOn ((hA.comp hF).comp hF) (hA.comp hA))
      (hOn ((hA.comp hF).comp hA) (hA.comp hA))
  have hOpp : IsPolyTime fun s =>
      (onTriRaw (firstFrame (afterFrame s)) (afterFrame (firstFrame s)) &&
      onTriRaw (afterFrame (afterFrame s)) (afterFrame (firstFrame s)) &&
      !decide (⌞firstFrame (afterFrame s)⌟ = ⌞firstFrame (firstFrame s)⌟) &&
      !decide (⌞afterFrame (afterFrame s)⌟ = ⌞firstFrame (firstFrame s)⌟)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (hOn (hA.comp hF) (hF.comp hA))
      (hOn (hA.comp hA) (hF.comp hA))) (polyNotB (polyNatEq (hA.comp hF) (hF.comp hF))))
      (polyNotB (polyNatEq (hA.comp hA) (hF.comp hF)))
  have hOpposite : ∀ {Y Z : List Bool → List Bool}, IsPolyTime Y → IsPolyTime Z →
      IsPolyTime fun s => oppositeRaw (Y s) (Z s) := fun hY hZ =>
    polyAnyF (P := fun c f => onTriRaw (firstFrame f) (afterFrame c) &&
      onTriRaw (afterFrame f) (afterFrame c) && !decide (⌞firstFrame f⌟ = ⌞firstFrame c⌟) &&
      !decide (⌞afterFrame f⌟ = ⌞firstFrame c⌟)) hOpp hZ hY
  have hTri : IsPolyTime fun s => triRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (hOpposite hF (polyPack (hA.comp hF) hA))
      (hOpposite hF (polyPack ((hA.comp hA).comp hF) hA)))
      (hOpposite hF (polyPack ((hA.comp hA).comp hA) hA))
  have hShare : IsPolyTime fun s => shareRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (combine Bool.or (combine Bool.or
      (combine Bool.and (hOn (hF.comp hF) hA) (hOn ((hF.comp hA).comp hF) hA))
      (combine Bool.and (hOn (hF.comp hF) hA) (hOn ((hF.comp hA).comp hA) hA)))
      (combine Bool.and (hOn ((hF.comp hA).comp hF) hA) (hOn ((hF.comp hA).comp hA) hA))))
      (combine Bool.and (combine Bool.and (hOn (hF.comp hF) hA) (hOn ((hF.comp hA).comp hF) hA))
        (hOn ((hF.comp hA).comp hA) hA))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hNodup
    (polyAllF (P := edgeRaw) hEdge hX hE)) (polyAll2 (P := fun _ e t =>
      onTriRaw (firstFrame e) t && onTriRaw (afterFrame e) t) hCov
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hE hW))
    (polyAllF (P := triRaw) hTri hE hW))
    (polyAllF (P := fun C t => allF shareRaw t C) (polyAllF (P := shareRaw) hShare hA hF) hW hW)

/-! ### The generic verifier

Adapted from `verify` and `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`: the verifier asks
that both parts decode and that a raw check `c` passes, and it is polynomial-time when `c` is. -/

private def verifyWith (c : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := EdgePartitionIntoTrianglesInstance) q.1).isSome &&
    (bitDecode (α := List (ℕ × ℕ × ℕ)) q.2).isSome && c q.1 q.2

private theorem polyVerifyWith {c : List Bool → List Bool → Bool}
    (hc : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => c (X s) (W s)) : IsPolyTime (verifyWith c) := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable EdgePartitionIntoTrianglesInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hcert : PolyDecodable (List (ℕ × ℕ × ℕ)) :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (hc hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verifyWith]

/-! ### The certificate is short -/

/-- **The certificate is short.** On an encoding `x` of an instance `(n, E)`, a list of `|E|`
triples with entries below `n` has an encoding of at most `16 (|x| + 1)²` bits. -/
private theorem length_bitEncode_le {x : List Bool} {i : EdgePartitionIntoTrianglesInstance}
    (hx : bitDecode x = some i) {C : List (ℕ × ℕ × ℕ)} (hlen : C.length = i.2.length)
    (hlt : ∀ t ∈ C, t.1 < i.1 ∧ t.2.1 < i.1 ∧ t.2.2 < i.1) :
    (bitEncode C).length ≤ 16 * (x.length + 1) ^ 2 := by
  obtain ⟨n, E⟩ := i
  obtain ⟨Np, Ep, rfl, hNp, hEp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  dsimp only at hlen hlt
  -- The size bound of the private `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP.lean`.
  have hs : n.size ≤ Np.length + 1 := by
    rw [← (Option.some.inj hNp : decodeNat Np = n), ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le Np
  have hE : E.length ≤ Ep.length := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hEp
  have ht : ∀ m ∈ C.map fun t => 2 * (bitEncode t).length + 1, m ≤ 10 * n.size + 5 := by
    intro m hm
    obtain ⟨t, htC, rfl⟩ := List.mem_map.mp hm
    obtain ⟨h₁, h₂, h₃⟩ := hlt t htC
    have e : (bitEncode t).length = 2 * t.1.size + 1 + (2 * t.2.1.size + t.2.2.size + 1) := by
      change (delimit (bitEncode t.1) ++ bitEncode t.2).length = _
      rw [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
        BinaryNatEncoding.length_bitEncode]
    have := Nat.size_le_size h₁.le
    have := Nat.size_le_size h₂.le
    have := Nat.size_le_size h₃.le
    omega
  have hC : (bitEncode C).length = (C.map fun t => 2 * (bitEncode t).length + 1).sum := by
    change (((C.map bitEncode).map delimit).flatten).length = _
    simp [List.length_flatten, Function.comp_def]
  have hsum := List.sum_le_length_nsmul _ _ ht
  rw [List.length_map, smul_eq_mul] at hsum
  rw [hC]
  simp only [List.length_append, length_delimit]
  have hCx : C.length ≤ 2 * Np.length + 1 + Ep.length := by omega
  have hsx : 10 * n.size + 5 ≤ 10 * (2 * Np.length + 1 + Ep.length + 1) + 5 := by omega
  calc (C.map fun t => 2 * (bitEncode t).length + 1).sum
      ≤ C.length * (10 * n.size + 5) := hsum
    _ ≤ (2 * Np.length + 1 + Ep.length) * (10 * (2 * Np.length + 1 + Ep.length + 1) + 5) :=
        Nat.mul_le_mul hCx hsx
    _ ≤ 16 * (2 * Np.length + 1 + Ep.length + 1) ^ 2 := by nlinarith

/-- **EDGE PARTITION INTO TRIANGLES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem edgePartitionIntoTriangles_mem_NP :
    edgePartitionIntoTrianglesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verifyWith checkRaw,
    polyVerifyWith polyCheckRaw, fun x => ?_⟩
  cases hx : bitDecode (α := EdgePartitionIntoTrianglesInstance) x with
  | none => simp [edgePartitionIntoTrianglesDec, verifyWith, hx]
  | some i =>
    simp only [edgePartitionIntoTrianglesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, hc, hlen, hlt⟩ := check_complete hw hf
      refine ⟨bitEncode C, by simpa using length_bitEncode_le hx hlen hlt, ?_⟩
      simpa [verifyWith, hx, checkRaw_eq hx (bitDecode_bitEncode C)] using hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List (ℕ × ℕ × ℕ)) w with
      | none => simp [verifyWith, hw] at hv
      | some C =>
        simp only [verifyWith, hx, hw, Option.isSome_some, Bool.true_and,
          checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTriangles
