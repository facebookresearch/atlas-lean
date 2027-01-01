/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# EDGE PARTITION INTO TRIANGLES belongs to NP

A certificate is a list `C` of triples of vertices. The check `check i C` on a decoded instance
`i = (n, E)` asks that the instance is well formed (no repeated pair, endpoints below `n`, no loop,
no pair listed in both orders), that each pair of `E` has both endpoints among the entries of some
triple, that for each entry `x` of a triple some pair of `E` has both endpoints among the entries
of the triple and neither endpoint equal to `x` (so that, as `E` has no loop, the other two entries
are joined by an edge), and that a triple two of whose entries, at different positions, are entries
of a second triple has all its entries among those of the second. The triangles of the partition
are the sets of entries of the triples.

* `check_sound`, `check_complete`: an instance for which some list passes the check is well formed
  and its edges are partitioned by triangles, and for a well-formed instance `(n, E)` whose edges
  are partitioned by triangles some list of `|E|` triples with entries below `n` passes the check.
* `polyRaw_check`: the check is a raw polynomial-time map of the instance and the list.
* `length_bitEncode_le`: a list of `|E|` triples with entries below `n` has an encoding of at most
  `7 L ^ 2` bits, where `L` is the length of the canonical encoding of `(n, E)`.
* `edgePartitionIntoTriangles_mem_NP`: EDGE PARTITION INTO TRIANGLES belongs to NP, by
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTriangles

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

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
    i.2.all (fun e => C.any fun t => onTri e.1 t && onTri e.2 t) &&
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
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hnd, hE⟩, hcov⟩, htri⟩, hsh⟩ := h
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
  refine ⟨hwf, (C.map vs).toFinset, fun t ht => ?_, fun u v huv => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    exact hclique c hc
  · obtain ⟨hne, hin⟩ := (SimpleGraph.fromRel_adj _ _ _).1 huv
    have hval : (u : ℕ) ≠ v := fun h => hne (Fin.ext h)
    obtain ⟨c, hc, hu, hv⟩ : ∃ c ∈ C, onTri u c = true ∧ onTri v c = true := by
      rcases hin with h | h
      · exact hcov _ h
      · obtain ⟨c, hc, h₁, h₂⟩ := hcov _ h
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
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_map,
      List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine ⟨⟨⟨⟨hnd, fun e he => ?_⟩, fun e he => ?_⟩, fun e he => ?_⟩,
      fun e he e' he' => ?_⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hE e he
      simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
        List.any_eq_false]
      exact ⟨⟨⟨h₁, h₂⟩, h₃⟩, fun g hg heq => h₄ (heq ▸ hg)⟩
    · obtain ⟨-, -, -, -, -, -, -, -, h₁, h₂⟩ := hf e he
      exact List.any_eq_true.mpr ⟨e, he, by simp [h₁, h₂]⟩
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

/-! ### Membership in NP -/

/-- **The check is raw polynomial-time** as a map of the instance and the list of triples. -/
private theorem polyRaw_check :
    PolyRaw fun z : EdgePartitionIntoTrianglesInstance × List (ℕ × ℕ × ℕ) => check z.1 z.2 := by
  simp only [check, opposite, twoOn, allOn, onTri, ← List.dedup_eq_self]
  fun_prop

/-- A list of `|E|` triples with entries below `n` has an encoding of at most `7 L ^ 2` bits, where
`L` is the length of the encoding of the instance `(n, E)`. -/
private theorem length_bitEncode_le {i : EdgePartitionIntoTrianglesInstance}
    {C : List (ℕ × ℕ × ℕ)} (hlen : C.length = i.2.length)
    (hlt : ∀ t ∈ C, t.1 < i.1 ∧ t.2.1 < i.1 ∧ t.2.2 < i.1) :
    (bitEncode C).length ≤ 7 * (bitEncode i).length ^ 2 := by
  have hi := PolyRaw.length_encode_prod i
  have hE := PolyRaw.length_le_encode_list i.2
  have hC := PolyRaw.length_encode_list_le C (3 * (bitEncode i).length) fun t ht => by
    obtain ⟨h₁, h₂, h₃⟩ := hlt t ht
    have := PolyRaw.length_encode_nat_mono h₁.le
    have := PolyRaw.length_encode_nat_mono h₂.le
    have := PolyRaw.length_encode_nat_mono h₃.le
    rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod]
    omega
  have hL : C.length ≤ (bitEncode i).length := by omega
  nlinarith [Nat.mul_le_mul_right (2 * (3 * (bitEncode i).length) + 1) hL]

/-- **EDGE PARTITION INTO TRIANGLES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem edgePartitionIntoTriangles_mem_NP :
    edgePartitionIntoTrianglesDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (P := fun i => WellFormed i ∧ EdgePartitionIntoTrianglesFeasible i) (fun x => ?_)
    polyRaw_check (fun _ _ => check_sound) (Polynomial.C 7 * Polynomial.X ^ 2) fun i hi => ?_
  · unfold edgePartitionIntoTrianglesDec
    cases bitDecode (α := EdgePartitionIntoTrianglesInstance) x <;> simp
  · obtain ⟨C, hc, hlen, hlt⟩ := check_complete hi.1 hi.2
    exact ⟨C, hc, by simpa using length_bitEncode_le hlen hlt⟩

end MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTriangles
