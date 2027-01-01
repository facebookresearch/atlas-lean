/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumKCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MINIMUM k-CUT belongs to NP

This module proves `minimumKCut_mem_NP`. A certificate for an instance `(n, E, k, B)` is a list `T`
of entries `(v, c)`, and the check accepts it when all of the following hold.

* `(n, E, k, B)` is well-formed.
* The entries `(v, c)` of `T` have distinct vertices `v < n`, and parts `c < k`.
* `k + t ≤ n + p`, where `T` has `t` entries and `p` distinct parts. With the previous conditions,
  the parts that `T` leaves out are at most as many as the vertices that it leaves out.
* The edges whose two ends are not listed in `T` with the same part have total weight at most `B`.

The number of vertices is written in binary, so a list of all vertices can be exponentially long.
The certificate built for a yes-instance lists only the endpoints of the edges, each with its part;
its encoding has length at most `3 N ^ 2`, where `N` is the length of the encoding of the instance.
Membership in NP then follows from `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumKCut

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded instances -/

-- A certificate: the list of entries `(v, c)` described in the module docstring.
private abbrev Certificate := List (ℕ × ℕ)

-- `T` lists both ends of the edge `e = (u, v, w)` with the same part.
private def joined (T : Certificate) (e : ℕ × ℕ × ℕ) : Bool :=
  T.any fun t => decide (t.1 = e.1) && decide ((e.2.1, t.2) ∈ T)

-- The test of `WellFormed`.
private def isWellFormed (i : MinimumKCutInstance) : Bool :=
  decide ((i.2.1.map fun e => (e.1, e.2.1)).dedup = i.2.1.map fun e => (e.1, e.2.1)) &&
    (i.2.1.all fun e => decide (e.1 < i.1) && decide (e.2.1 < i.1) && !decide (e.1 = e.2.1) &&
      i.2.1.all fun e' => !decide ((e'.1, e'.2.1) = (e.2.1, e.1))) &&
    decide (2 ≤ i.2.2.1) && decide (i.2.2.1 ≤ i.1)

-- The check of a certificate `T` against a decoded instance `(n, E, k, B)`.
private def check (i : MinimumKCutInstance) (T : Certificate) : Bool :=
  isWellFormed i && decide ((T.map Prod.fst).dedup = T.map Prod.fst) &&
    (T.all fun t => decide (t.1 < i.1) && decide (t.2 < i.2.2.1)) &&
    decide (i.2.2.1 + T.length ≤ i.1 + (T.map Prod.snd).dedup.length) &&
    decide (((i.2.1.filter fun e => !joined T e).map fun e => e.2.2).sum ≤ i.2.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check :
    PolyRaw fun z : MinimumKCutInstance × Certificate => check z.1 z.2 := by
  unfold check isWellFormed joined
  fun_prop

private theorem isWellFormed_iff {i : MinimumKCutInstance} :
    isWellFormed i = true ↔ WellFormed i := by
  simp [isWellFormed, WellFormed, and_assoc, List.dedup_eq_self, imp_iff_not_or]

private theorem joined_iff {T : Certificate} {e : ℕ × ℕ × ℕ} :
    joined T e = true ↔ ∃ c, (e.1, c) ∈ T ∧ (e.2.1, c) ∈ T := by
  simp [joined]

/-- **Soundness.** If the check accepts a certificate for an instance `(n, E, k, B)`, then the
instance is well-formed and its vertices have a partition into `k` nonempty parts of cut weight at
most `B`. -/
private theorem check_sound {i : MinimumKCutInstance} {T : Certificate} (h : check i T = true) :
    WellFormed i ∧ MinimumKCutFeasible i := by
  classical
  obtain ⟨n, E, k, B⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.dedup_eq_self,
    isWellFormed_iff] at h
  obtain ⟨⟨⟨⟨hw, hnd⟩, hT⟩, hc⟩, hB⟩ := h
  refine ⟨hw, ?_⟩
  -- The parts that `T` leaves out inject into the vertices that `T` leaves out.
  obtain ⟨f⟩ : Nonempty (↥(Finset.range k \ (T.map Prod.snd).toFinset) ↪
      ↥(Finset.range n \ (T.map Prod.fst).toFinset)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff_of_subset,
      Finset.card_sdiff_of_subset, Finset.card_range, Finset.card_range,
      List.toFinset_card_of_nodup hnd, List.card_toFinset, List.length_map]
    · omega
    · intro v hv
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
      exact Finset.mem_range.2 (hT t ht).1
    · intro c hc
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hc)
      exact Finset.mem_range.2 (hT t ht).2
  -- `r v c`: the vertex `v` gets the part `c`, from `T` or as the vertex that fills `c`.
  let r (v c : ℕ) : Prop := (v, c) ∈ T ∨ ∃ h, (f ⟨c, h⟩ : ℕ) = v
  have hr : ∀ v c, r v c → v < n ∧ c < k := by
    rintro v c (h | ⟨h, rfl⟩)
    · exact hT _ h
    · exact ⟨Finset.mem_range.1 (Finset.mem_sdiff.1 (f ⟨c, h⟩).2).1,
        Finset.mem_range.1 (Finset.mem_sdiff.1 h).1⟩
  have hout : ∀ v c c', (v, c) ∈ T → ∀ h, (f ⟨c', h⟩ : ℕ) ≠ v := fun v c c' hv h he =>
    (Finset.mem_sdiff.1 (f ⟨c', h⟩).2).2 (he ▸ List.mem_toFinset.2 (List.mem_map_of_mem hv))
  have huniq : ∀ v c c', r v c → r v c' → c = c' := by
    rintro v c c' (h | ⟨h, he⟩) (h' | ⟨h', he'⟩)
    · exact congrArg Prod.snd (List.inj_on_of_nodup_map hnd h h' rfl)
    · exact absurd he' (hout v c c' h h')
    · exact absurd he (hout v c' c h' h)
    · exact congrArg Subtype.val (f.injective (Subtype.ext (he.trans he'.symm)))
  let part (v : ℕ) : ℕ := if h : ∃ c, r v c then h.choose else 0
  have hpart : ∀ v c, r v c → part v = c := fun v c h => by
    have hex : ∃ c, r v c := ⟨c, h⟩
    simp only [part, hex, ↓reduceDIte]
    exact huniq v _ _ hex.choose_spec h
  refine ⟨part, fun v _ => ?_, fun c hc => ?_, le_trans ?_ hB⟩
  · by_cases hex : ∃ c, r v c
    · obtain ⟨c, h⟩ := hex
      exact hpart v c h ▸ (hr v c h).2
    · simpa only [part, hex, ↓reduceDIte] using hw.2.2.1.trans_lt' Nat.two_pos
  · obtain ⟨v, hv⟩ : ∃ v, r v c := by
      by_cases hcT : c ∈ (T.map Prod.snd).toFinset
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hcT)
        exact ⟨t.1, Or.inl ht⟩
      · exact ⟨_, Or.inr ⟨Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hc, hcT⟩, rfl⟩⟩
    exact ⟨v, (hr v c hv).1, hpart v c hv⟩
  · -- An edge that `part` cuts is not joined in `T`.
    refine ((List.monotone_filter_right E fun e he => ?_).map _).sum_le_sum fun _ _ => Nat.zero_le _
    rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, joined_iff]
    rintro ⟨c, hu, hv⟩
    exact of_decide_eq_true he ((hpart _ c (Or.inl hu)).trans (hpart _ c (Or.inl hv)).symm)

/-- **Completeness.** A well-formed instance `(n, E, k, B)` whose vertices have a partition into `k`
nonempty parts of cut weight at most `B` has an accepted certificate whose encoding has length at
most `3 N ^ 2`, where `N` is the length of the encoding of the instance. -/
private theorem check_complete {i : MinimumKCutInstance} (hw : WellFormed i)
    (hf : MinimumKCutFeasible i) :
    ∃ T, check i T = true ∧ (bitEncode T).length ≤ 3 * (bitEncode i).length ^ 2 := by
  have hwf := isWellFormed_iff.2 hw
  obtain ⟨n, E, k, B⟩ := i
  obtain ⟨-, hE, -, hkn⟩ := hw
  obtain ⟨part, hlt, hon, hcut⟩ := hf
  dsimp only at hE hkn hlt hon hcut
  -- The certificate lists the endpoints of the edges, each with its part.
  obtain ⟨U, hUd, hUl, hmem⟩ : ∃ U : List ℕ, U.Nodup ∧ U.length ≤ 2 * E.length ∧
      ∀ v, v ∈ U ↔ ∃ e ∈ E, v = e.1 ∨ v = e.2.1 :=
    ⟨(E.flatMap fun e => [e.1, e.2.1]).dedup, List.nodup_dedup _,
      (List.dedup_sublist _).length_le.trans (by simp [List.length_flatMap, Nat.mul_comm]),
      by simp⟩
  have hUn : ∀ v ∈ U, v < n := fun v hv => by
    obtain ⟨e, he, rfl | rfl⟩ := (hmem v).1 hv
    · exact (hE e he).1
    · exact (hE e he).2.1
  have hjoin : ∀ e ∈ E, (!joined (U.map fun v => (v, part v)) e) = decide (part e.1 ≠ part e.2.1) :=
    fun e he => by
      have h₁ := (hmem e.1).2 ⟨e, he, Or.inl rfl⟩
      have h₂ := (hmem e.2.1).2 ⟨e, he, Or.inr rfl⟩
      rw [decide_not, Bool.not_inj_iff, Bool.eq_iff_iff, joined_iff]
      simp [h₁, h₂, eq_comm]
  refine ⟨U.map fun v => (v, part v), ?_, ?_⟩
  · simp only [check, hwf, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.dedup_eq_self, List.map_map, Function.comp_def, List.map_id', List.length_map,
      List.filter_congr hjoin]
    refine ⟨⟨⟨hUd, fun t ht => ?_⟩, ?_⟩, hcut⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
      exact ⟨hUn v hv, hlt v (hUn v hv)⟩
    · change k + U.length ≤ n + (U.map part).dedup.length
      -- The parts without an endpoint have vertices, and none of these is an endpoint.
      choose! g hgn hg using hon
      have hle : (Finset.range k \ (U.map part).toFinset).card ≤
          (Finset.range n \ U.toFinset).card := by
        refine Finset.card_le_card_of_injOn g (fun c hc => ?_) fun c hc c' hc' h => ?_
        · obtain ⟨hc, hcU⟩ := Finset.mem_sdiff.1 hc
          have hc := Finset.mem_range.1 hc
          refine Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (hgn c hc), fun h => ?_⟩)
          exact hcU (List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.mem_toFinset.1 h, hg c hc⟩))
        · rw [← hg c (Finset.mem_range.1 (Finset.mem_sdiff.1 hc).1), h,
            hg c' (Finset.mem_range.1 (Finset.mem_sdiff.1 hc').1)]
      have h₁ := Finset.le_card_sdiff (U.map part).toFinset (Finset.range k)
      have h₂ := Finset.card_sdiff_add_card_eq_card (s := U.toFinset) (t := Finset.range n)
        fun v hv => Finset.mem_range.2 (hUn v (List.mem_toFinset.1 hv))
      rw [Finset.card_range, List.card_toFinset] at h₁
      rw [Finset.card_range, List.toFinset_card_of_nodup hUd] at h₂
      omega
  · -- At most `2 |E|` entries, each of two numbers at most `n`.
    have hl := PolyRaw.length_encode_list_le (U.map fun v => (v, part v))
      (3 * (bitEncode n).length + 1) fun t ht => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
        have h₁ := PolyRaw.length_encode_nat_mono (hUn v hv).le
        have h₂ := PolyRaw.length_encode_nat_mono ((hlt v (hUn v hv)).le.trans hkn)
        rw [PolyRaw.length_encode_prod]
        dsimp only
        omega
    have hEl := PolyRaw.length_le_encode_list E
    rw [List.length_map] at hl
    generalize hN : (bitEncode (α := MinimumKCutInstance) (n, E, k, B)).length = N
    simp only [PolyRaw.length_encode_prod] at hN
    calc
      _ ≤ U.length * (2 * (3 * (bitEncode n).length + 1) + 1) := hl
      _ ≤ N * (3 * N) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * N ^ 2 := by ring

/-- **MINIMUM k-CUT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem minimumKCut_mem_NP :
    minimumKCutDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MinimumKCutFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn
      (polyCanonical_prod cn cn))) (polyCanonical_prod cn cn)))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn
      (polyDecodable_prod dn dn))) (polyDecodable_prod dn dn)))
    (polyCanonical_list (polyCanonical_prod cn cn)) (polyDecodable_list (polyDecodable_prod dn dn))
    (fun x => ?_) polyRaw_check (fun _ _ => check_sound) (3 * Polynomial.X ^ 2)
    fun i hi => by simpa using check_complete hi.1 hi.2
  unfold minimumKCutDec
  cases bitDecode (α := MinimumKCutInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.MinimumKCut
