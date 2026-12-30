/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Logic.Relation
import all MathlibExt.Combinatorics.Enumerative.Nontrivial1234_3412Classes.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Order.Fin.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Nontrivial {1234, 3412}-equivalence classes

The number of nontrivial classes of `S_n` under the {1234, 3412}-replacement move is
`(n^3 + 6n^2 - 55n + 54)/6` for `n ≥ 7`. The definitions and the structural part of the proof
are in `MathlibExt.Combinatorics.Enumerative.Nontrivial1234_3412Classes.Basic`, imported with
`import all` because they are private; this module adds the kernel-checked finite certificates
and the final count.
-/

namespace MetaMathlibExt

private def ntCode {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun i => (σ i).val

private lemma ntCode_getD {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) (hi : i < n) :
    (ntCode σ).getD i 0 = (σ ⟨i, hi⟩).val := by
  rw [List.getD_eq_getElem]
  · simp [ntCode]
  · simpa [ntCode] using hi

private lemma ntCode_injective {n : ℕ} :
    Function.Injective (ntCode : Equiv.Perm (Fin n) → List ℕ) := by
  intro σ τ h
  apply Equiv.Perm.ext
  intro i
  apply Fin.ext
  have hf : (fun i : Fin n => (σ i).val) = fun i : Fin n => (τ i).val :=
    List.ofFn_injective h
  exact congrFun hf i

private lemma ntCode_mem_permutations' {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ntCode σ ∈ List.permutations' (List.range n) := by
  rw [List.mem_permutations']
  have hnodup : (ntCode σ).Nodup := by
    unfold ntCode
    apply List.nodup_ofFn.mpr
    intro i j h
    exact σ.injective (Fin.ext h)
  apply (List.perm_ext_iff_of_nodup hnodup List.nodup_range).2
  intro a
  unfold ntCode
  rw [List.mem_ofFn']
  constructor
  · rintro ⟨i, rfl⟩
    exact List.mem_range.mpr (σ i).is_lt
  · intro ha
    have ha' := List.mem_range.mp ha
    obtain ⟨i, hi⟩ := σ.surjective ⟨a, ha'⟩
    exact ⟨i, congrArg Fin.val hi⟩

private lemma ntExists_perm_code {n : ℕ} {s : List ℕ}
    (hs : s ∈ List.permutations' (List.range n)) :
    ∃ σ : Equiv.Perm (Fin n), ntCode σ = s := by
  have hp : s.Perm (List.range n) := List.mem_permutations'.mp hs
  have hlen : s.length = n := by simpa using hp.length_eq
  have hnodup : s.Nodup := hp.nodup_iff.mpr List.nodup_range
  let idx : Fin n → Fin s.length := fun i => ⟨i.val, by rw [hlen]; exact i.is_lt⟩
  let f : Fin n → Fin n := fun i =>
    ⟨s.get (idx i), List.mem_range.mp (hp.mem_iff.mp (s.get_mem (idx i)))⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hget : s.get (idx i) = s.get (idx j) := congrArg Fin.val hij
    have hidx : idx i = idx j := hnodup.get_inj_iff.mp hget
    apply Fin.ext
    simpa only [idx] using congrArg Fin.val hidx
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f
    (Finite.injective_iff_bijective.mp hinj)
  refine ⟨σ, ?_⟩
  apply List.ext_getElem
  · simpa [ntCode] using hlen.symm
  · intro i hiCode hiS
    have hi : i < n := by simpa [ntCode] using hiCode
    simp only [ntCode, List.getElem_ofFn]
    change (f ⟨i, hi⟩).val = s[i]
    rfl

private noncomputable def ntPermOfCode {n : ℕ} (s : List ℕ)
    (hs : s ∈ List.permutations' (List.range n)) : Equiv.Perm (Fin n) :=
  Classical.choose (ntExists_perm_code hs)

private lemma ntCode_permOfCode {n : ℕ} (s : List ℕ)
    (hs : s ∈ List.permutations' (List.range n)) :
    ntCode (ntPermOfCode s hs) = s :=
  Classical.choose_spec (ntExists_perm_code hs)

private def ntQuads (n : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun a => (List.range n).flatMap fun b =>
    (List.range n).flatMap fun c => (List.range n).filterMap fun d =>
      if a < b ∧ b < c ∧ c < d then some (a, b, c, d) else none

private def ntHasPatB (q : List (ℕ × ℕ × ℕ × ℕ)) (s : List ℕ) : Bool :=
  q.any fun (a, b, c, d) =>
    let x := s.getD a 0
    let y := s.getD b 0
    let z := s.getD c 0
    let w := s.getD d 0
    (x < y && y < z && z < w) || (z < w && w < x && x < y)

private def ntSemiVal (n j i : ℕ) : ℕ :=
  (j + n - 1 - i) % n

private def ntInTB (n : ℕ) (s : List ℕ) : Bool :=
  (List.range n).any fun j => (List.range n).any fun p =>
    (List.range n).any fun q => p != q && (List.range n).all fun i =>
      s.getD i 0 == if i = p then ntSemiVal n j q
        else if i = q then ntSemiVal n j p else ntSemiVal n j i

private def ntIsGB (n : ℕ) (q : List (ℕ × ℕ × ℕ × ℕ)) (s : List ℕ) : Bool :=
  s.headD 0 != n - 1 && s.getLastD 0 != 0 && ntHasPatB q s && !ntInTB n s

private def ntNbrAt (s : List ℕ) (q : ℕ × ℕ × ℕ × ℕ) : Option (List ℕ) :=
  let (a, b, c, d) := q
  let x := s.getD a 0
  let y := s.getD b 0
  let z := s.getD c 0
  let w := s.getD d 0
  if (x < y && y < z && z < w) || (z < w && w < x && x < y) then
    some (((((s.set a z).set c x).set b w).set d y))
  else none

private def ntNbrs (q : List (ℕ × ℕ × ℕ × ℕ)) (s : List ℕ) : List (List ℕ) :=
  q.filterMap (ntNbrAt s)

private def ntFact : ℕ → ℕ
  | 0 => 1
  | k + 1 => (k + 1) * ntFact k

private def ntLehmer : List ℕ → ℕ
  | [] => 0
  | x :: xs => (xs.countP (· < x)) * ntFact xs.length + ntLehmer xs

private lemma ntQuad_mem {n : ℕ} {a b c d : Fin n}
    (hab : a.val < b.val) (hbc : b.val < c.val) (hcd : c.val < d.val) :
    (a.val, b.val, c.val, d.val) ∈ ntQuads n := by
  simp [ntQuads, a.is_lt, b.is_lt, c.is_lt, d.is_lt, hab, hbc, hcd]

private lemma nt_mem_quads_iff {n a b c d : ℕ} :
    (a, b, c, d) ∈ ntQuads n ↔
      a < n ∧ b < n ∧ c < n ∧ d < n ∧ a < b ∧ b < c ∧ c < d := by
  simp [ntQuads]

private lemma ntHasPatB_of_pat {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : ntPat n σ) : ntHasPatB (ntQuads n) (ntCode σ) = true := by
  unfold ntHasPatB
  rw [List.any_eq_true]
  rcases hσ with ⟨a, b, c, d, hab, hbc, hcd, hvab, hvbc, hvcd⟩ |
    ⟨a, b, c, d, hab, hbc, hcd, hvcd, hvda, hvab⟩
  · refine ⟨(a.val, b.val, c.val, d.val), ntQuad_mem hab hbc hcd, ?_⟩
    dsimp only
    rw [ntCode_getD σ a.val a.is_lt, ntCode_getD σ b.val b.is_lt,
      ntCode_getD σ c.val c.is_lt, ntCode_getD σ d.val d.is_lt]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inl ⟨⟨hvab, hvbc⟩, hvcd⟩
  · refine ⟨(a.val, b.val, c.val, d.val), ntQuad_mem hab hbc hcd, ?_⟩
    dsimp only
    rw [ntCode_getD σ a.val a.is_lt, ntCode_getD σ b.val b.is_lt,
      ntCode_getD σ c.val c.is_lt, ntCode_getD σ d.val d.is_lt]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inr ⟨⟨hvcd, hvda⟩, hvab⟩

private lemma ntHasPatB_sound {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : ntHasPatB (ntQuads n) (ntCode σ) = true) : ntPat n σ := by
  unfold ntHasPatB at hσ
  rw [List.any_eq_true] at hσ
  obtain ⟨⟨a, b, c, d⟩, hquad, hpat⟩ := hσ
  obtain ⟨ha, hb, hc, hd, hab, hbc, hcd⟩ := nt_mem_quads_iff.mp hquad
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpat
  rw [ntCode_getD σ a ha, ntCode_getD σ b hb,
    ntCode_getD σ c hc, ntCode_getD σ d hd] at hpat
  rcases hpat with h1234 | h3412
  · exact Or.inl ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩,
      hab, hbc, hcd, h1234.1.1, h1234.1.2, h1234.2⟩
  · exact Or.inr ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩,
      hab, hbc, hcd, h3412.1.1, h3412.1.2, h3412.2⟩

private lemma ntSemiVal_eq_beta {n j i : ℕ} (hj : j + 1 ≤ n) (hi : i < n) :
    ntSemiVal n j i = ((ntBeta n j hj) ⟨i, hi⟩).val := by
  rw [ntBeta_val]
  unfold ntSemiVal
  by_cases hij : i < j
  · rw [ite_eq_left hij]
    have heq : j + n - 1 - i = n + (j - 1 - i) := by omega
    have ha : j - 1 - i < n := by omega
    rw [heq, Nat.add_mod]
    simp only [Nat.mod_self, zero_add, Nat.mod_eq_of_lt ha]
  · rw [ite_eq_right hij]
    have hlt : j + n - 1 - i < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    change j + n - 1 - i = n + j - 1 - i
    omega

private lemma ntInTB_sound {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : ntInTB n (ntCode σ) = true) :
    ∃ j : ℕ, ∃ hj : j + 1 ≤ n, σ ∈ ntT n j hj := by
  unfold ntInTB at h
  rw [List.any_eq_true] at h
  obtain ⟨j, hjmem, h⟩ := h
  rw [List.any_eq_true] at h
  obtain ⟨p, hpmem, h⟩ := h
  rw [List.any_eq_true] at h
  obtain ⟨q, hqmem, h⟩ := h
  rw [Bool.and_eq_true] at h
  obtain ⟨hpq, hall⟩ := h
  have hjlt := List.mem_range.mp hjmem
  have hplt := List.mem_range.mp hpmem
  have hqlt := List.mem_range.mp hqmem
  have hjn : j + 1 ≤ n := by omega
  have hpq' : p ≠ q := by
    intro heq
    subst q
    simp at hpq
  let P : Fin n := ⟨p, hplt⟩
  let Q : Fin n := ⟨q, hqlt⟩
  have hPQ : P ≠ Q := by
    intro heq
    exact hpq' (congrArg Fin.val heq)
  refine ⟨j, hjn, P, Q, hPQ, ?_⟩
  apply Equiv.Perm.ext
  intro i
  apply Fin.ext
  rw [Equiv.Perm.mul_apply]
  by_cases hiP : i = P
  · subst i
    rw [Equiv.swap_apply_left]
    have heq := (List.all_eq_true.mp hall) p hpmem
    rw [beq_iff_eq] at heq
    rw [ntCode_getD σ p hplt, ite_eq_left rfl,
      ntSemiVal_eq_beta hjn hqlt] at heq
    exact heq
  · by_cases hiQ : i = Q
    · subst i
      rw [Equiv.swap_apply_right]
      have heq := (List.all_eq_true.mp hall) q hqmem
      rw [beq_iff_eq] at heq
      have hqp : q ≠ p := Ne.symm hpq'
      rw [ntCode_getD σ q hqlt, ite_eq_right hqp, ite_eq_left rfl,
        ntSemiVal_eq_beta hjn hplt] at heq
      exact heq
    · rw [Equiv.swap_apply_of_ne_of_ne hiP hiQ]
      have heq := (List.all_eq_true.mp hall) i.val
        (List.mem_range.mpr i.is_lt)
      rw [beq_iff_eq] at heq
      have hip : i.val ≠ p := fun heq' => hiP (Fin.ext heq')
      have hiq : i.val ≠ q := fun heq' => hiQ (Fin.ext heq')
      rw [ntCode_getD σ i.val i.is_lt, ite_eq_right hip, ite_eq_right hiq,
        ntSemiVal_eq_beta hjn i.is_lt] at heq
      exact heq

private lemma ntIsGB_of_memG7 {σ : Equiv.Perm (Fin 7)} (hσ : σ ∈ ntG 6) :
    ntIsGB 7 (ntQuads 7) (ntCode σ) = true := by
  simp only [ntIsGB, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨?_, ?_⟩, ntHasPatB_of_pat hσ.2.1⟩, ?_⟩
  · apply bne_iff_ne.mpr
    simp only [ntCode, List.ofFn_succ, List.headD_cons]
    intro heq
    apply hσ.1.1
    apply Fin.ext
    simpa using heq
  · apply bne_iff_ne.mpr
    simp only [ntCode]
    rw [show (List.ofFn fun i : Fin 7 => (σ i).val).getLastD 0 =
      (σ (Fin.last 6)).val by simp [List.ofFn_succ]]
    intro heq
    apply hσ.1.2
    apply Fin.ext
    exact heq
  · apply Bool.eq_false_iff.mpr
    intro hT
    obtain ⟨j, hj, hσT⟩ := ntInTB_sound hT
    exact hσ.2.2 j hj ⟨hσT, hσ.2.1⟩

private lemma ntIsGB_of_memG8 {σ : Equiv.Perm (Fin 8)} (hσ : σ ∈ ntG 7) :
    ntIsGB 8 (ntQuads 8) (ntCode σ) = true := by
  simp only [ntIsGB, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨?_, ?_⟩, ntHasPatB_of_pat hσ.2.1⟩, ?_⟩
  · apply bne_iff_ne.mpr
    simp only [ntCode, List.ofFn_succ, List.headD_cons]
    intro heq
    apply hσ.1.1
    apply Fin.ext
    simpa using heq
  · apply bne_iff_ne.mpr
    simp only [ntCode]
    rw [show (List.ofFn fun i : Fin 8 => (σ i).val).getLastD 0 =
      (σ (Fin.last 7)).val by simp [List.ofFn_succ]]
    intro heq
    apply hσ.1.2
    apply Fin.ext
    exact heq
  · apply Bool.eq_false_iff.mpr
    intro hT
    obtain ⟨j, hj, hσT⟩ := ntInTB_sound hT
    exact hσ.2.2 j hj ⟨hσT, hσ.2.1⟩

private lemma ntCode_double_swap {n : ℕ} (σ : Equiv.Perm (Fin n))
    {a b c d : Fin n} (hab : a.val < b.val) (hbc : b.val < c.val)
    (hcd : c.val < d.val) :
    ntCode (σ * Equiv.swap a c * Equiv.swap b d) =
      ((((ntCode σ).set a.val (σ c).val).set c.val (σ a).val).set b.val
        (σ d).val).set d.val (σ b).val := by
  apply List.ext_getElem
  · simp [ntCode]
  · intro i hi₁ hi₂
    have hi : i < n := by simpa [ntCode] using hi₁
    have hac : a ≠ c := by
      intro h
      subst c
      omega
    have had : a ≠ d := by
      intro h
      subst d
      omega
    have hbc' : b ≠ c := by
      intro h
      subst c
      omega
    have hbd : b ≠ d := by
      intro h
      subst d
      omega
    have hcd' : c ≠ d := by
      intro h
      subst d
      omega
    have hab' : a ≠ b := by
      intro h
      subst b
      omega
    simp only [List.getElem_set]
    simp only [ntCode, List.getElem_ofFn]
    simp only [Equiv.Perm.mul_apply]
    by_cases hia : i = a.val
    · have hiA : (⟨i, hi⟩ : Fin n) = a := Fin.ext hia
      subst hiA
      rw [Equiv.swap_apply_of_ne_of_ne hab' had, Equiv.swap_apply_left]
      split_ifs <;> try omega
    · by_cases hib : i = b.val
      · have hiB : (⟨i, hi⟩ : Fin n) = b := Fin.ext hib
        subst hiB
        rw [Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm had) (Ne.symm hcd')]
        split_ifs <;> try omega
      · by_cases hic : i = c.val
        · have hiC : (⟨i, hi⟩ : Fin n) = c := Fin.ext hic
          subst hiC
          rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hbc') hcd',
            Equiv.swap_apply_right]
          split_ifs <;> try omega
        · by_cases hid : i = d.val
          · have hiD : (⟨i, hi⟩ : Fin n) = d := Fin.ext hid
            subst hiD
            rw [Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne (Ne.symm hab') hbc']
            split_ifs <;> try omega
          · have hiA : (⟨i, hi⟩ : Fin n) ≠ a := fun h => hia (congrArg Fin.val h)
            have hiB : (⟨i, hi⟩ : Fin n) ≠ b := fun h => hib (congrArg Fin.val h)
            have hiC : (⟨i, hi⟩ : Fin n) ≠ c := fun h => hic (congrArg Fin.val h)
            have hiD : (⟨i, hi⟩ : Fin n) ≠ d := fun h => hid (congrArg Fin.val h)
            rw [Equiv.swap_apply_of_ne_of_ne hiB hiD,
              Equiv.swap_apply_of_ne_of_ne hiA hiC]
            simp only [ite_eq_right (Ne.symm hid), ite_eq_right (Ne.symm hib),
              ite_eq_right (Ne.symm hic), ite_eq_right (Ne.symm hia)]

private lemma ntNbrs_sound {n : ℕ} {σ : Equiv.Perm (Fin n)} {t : List ℕ}
    (ht : t ∈ ntNbrs (ntQuads n) (ntCode σ)) :
    ∃ τ : Equiv.Perm (Fin n), ntCode τ = t ∧
      (ntMove n σ τ ∨ ntMove n τ σ) := by
  unfold ntNbrs at ht
  rw [List.mem_filterMap] at ht
  obtain ⟨⟨a, b, c, d⟩, hquad, hstep⟩ := ht
  unfold ntNbrAt at hstep
  obtain ⟨ha, hb, hc, hd, hab, hbc, hcd⟩ := nt_mem_quads_iff.mp hquad
  have hpat :
      (((ntCode σ).getD a 0 < (ntCode σ).getD b 0 &&
          (ntCode σ).getD b 0 < (ntCode σ).getD c 0 &&
          (ntCode σ).getD c 0 < (ntCode σ).getD d 0) ||
        ((ntCode σ).getD c 0 < (ntCode σ).getD d 0 &&
          (ntCode σ).getD d 0 < (ntCode σ).getD a 0 &&
          (ntCode σ).getD a 0 < (ntCode σ).getD b 0)) = true := by
    by_contra hfalse
    have heq :
        (((ntCode σ).getD a 0 < (ntCode σ).getD b 0 &&
            (ntCode σ).getD b 0 < (ntCode σ).getD c 0 &&
            (ntCode σ).getD c 0 < (ntCode σ).getD d 0) ||
          ((ntCode σ).getD c 0 < (ntCode σ).getD d 0 &&
            (ntCode σ).getD d 0 < (ntCode σ).getD a 0 &&
            (ntCode σ).getD a 0 < (ntCode σ).getD b 0)) = false :=
      Bool.eq_false_iff.mpr hfalse
    simp only [heq, Bool.false_eq_true, ↓reduceIte] at hstep
    contradiction
  have hresult : t =
      (((((ntCode σ).set a ((ntCode σ).getD c 0)).set c
        ((ntCode σ).getD a 0)).set b ((ntCode σ).getD d 0)).set d
          ((ntCode σ).getD b 0)) := by
    simpa only [hpat, ↓reduceIte, Option.some.injEq] using hstep.symm
  let A : Fin n := ⟨a, ha⟩
  let B : Fin n := ⟨b, hb⟩
  let C : Fin n := ⟨c, hc⟩
  let D : Fin n := ⟨d, hd⟩
  let τ := σ * Equiv.swap A C * Equiv.swap B D
  refine ⟨τ, ?_, ?_⟩
  · rw [hresult]
    change ntCode (σ * Equiv.swap A C * Equiv.swap B D) = _
    rw [ntCode_getD σ a ha, ntCode_getD σ b hb,
      ntCode_getD σ c hc, ntCode_getD σ d hd]
    exact ntCode_double_swap σ hab hbc hcd
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpat
    rw [ntCode_getD σ a ha, ntCode_getD σ b hb,
      ntCode_getD σ c hc, ntCode_getD σ d hd] at hpat
    rcases hpat with h1234 | h3412
    · exact Or.inl (ntMove_of_1234 hab hbc hcd h1234.1.1 h1234.1.2 h1234.2)
    · exact Or.inr (ntMove_of_3412 hab hbc hcd h3412.1.1 h3412.1.2 h3412.2)

private lemma ntMove_code_mem_nbrs {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (h : ntMove n σ τ) : ntCode τ ∈ ntNbrs (ntQuads n) (ntCode σ) := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, hvab, hvbc, hvcd,
    ht1, ht2, ht3, ht4, hrest⟩ := h
  have hτ := ntMove_eq hab hbc hcd hvab hvbc hvcd ht1 ht2 ht3 ht4 hrest
  rw [hτ]
  unfold ntNbrs
  rw [List.mem_filterMap]
  refine ⟨(a.val, b.val, c.val, d.val), ntQuad_mem hab hbc hcd, ?_⟩
  unfold ntNbrAt
  have hcond :
      (((ntCode σ).getD a.val 0 < (ntCode σ).getD b.val 0 &&
          (ntCode σ).getD b.val 0 < (ntCode σ).getD c.val 0 &&
          (ntCode σ).getD c.val 0 < (ntCode σ).getD d.val 0) ||
        ((ntCode σ).getD c.val 0 < (ntCode σ).getD d.val 0 &&
          (ntCode σ).getD d.val 0 < (ntCode σ).getD a.val 0 &&
          (ntCode σ).getD a.val 0 < (ntCode σ).getD b.val 0)) = true := by
    rw [ntCode_getD σ a.val a.is_lt, ntCode_getD σ b.val b.is_lt,
      ntCode_getD σ c.val c.is_lt, ntCode_getD σ d.val d.is_lt]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inl ⟨⟨hvab, hvbc⟩, hvcd⟩
  simp only [hcond, ↓reduceIte, Option.some.injEq]
  rw [ntCode_getD σ a.val a.is_lt, ntCode_getD σ b.val b.is_lt,
    ntCode_getD σ c.val c.is_lt, ntCode_getD σ d.val d.is_lt]
  exact (ntCode_double_swap σ hab hbc hcd).symm

private def ntRepCodes5 : List (List ℕ) :=
  [[0, 1, 2, 3, 4], [0, 1, 2, 4, 3], [0, 1, 3, 2, 4],
    [0, 1, 3, 4, 2], [0, 1, 4, 2, 3], [0, 2, 1, 3, 4],
    [1, 0, 2, 3, 4], [1, 2, 3, 4, 0], [4, 0, 1, 2, 3]]

private def ntRepCodes6 : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 5, 4], [0, 1, 2, 4, 5, 3],
    [0, 1, 2, 5, 4, 3], [0, 1, 4, 3, 2, 5], [0, 1, 5, 3, 4, 2],
    [0, 2, 1, 3, 5, 4], [0, 3, 2, 1, 4, 5], [1, 0, 2, 4, 3, 5],
    [1, 2, 3, 4, 5, 0], [1, 2, 3, 5, 4, 0], [1, 2, 4, 3, 5, 0],
    [1, 2, 4, 5, 3, 0], [1, 2, 5, 3, 4, 0], [1, 3, 2, 4, 5, 0],
    [2, 1, 3, 4, 5, 0], [2, 3, 4, 5, 1, 0], [5, 0, 1, 2, 3, 4],
    [5, 0, 1, 2, 4, 3], [5, 0, 1, 3, 2, 4], [5, 0, 1, 3, 4, 2],
    [5, 0, 1, 4, 2, 3], [5, 0, 2, 1, 3, 4], [5, 1, 0, 2, 3, 4],
    [5, 1, 2, 3, 4, 0], [5, 4, 0, 1, 2, 3]]

private def ntJoin64 (chunks : List ℕ) : ℕ :=
  chunks.foldl (fun acc chunk => (acc <<< 64) + chunk) 0

private def ntL5 : ℕ :=
  ntJoin64 [
    0xfffffff8,
    0xfffffffffffffff8,
    0xf07523f5fffff0ff,
    0xfff6fff5f2ff01f4,
    0xff10fffffffffff4,
    0xfffffff6ffffff75,
    0xf3fffff6fffff2f0,
    0xfff4ff23f5f43210,
  ]

private def ntD5 : ℕ :=
  ntJoin64 [
    0xfffffff1,
    0xfffffffffffffff0,
    0xf11111f1fffff1ff,
    0xfff1fff2f1ff11f1,
    0xff11fffffffffff2,
    0xfffffff1ffffff02,
    0xf2fffff0fffff2f1,
    0xfff2ff22f0f00000,
  ]

private def ntL6 : ℕ :=
  ntJoin64 [
    0xffff,
    0xfffff9ffffffffff,
    0xfffffffff9fc7169,
    0xd3f6ffffffc7ffff,
    0xff7ffff6fcfff8cb,
    0xf5ffe51fffffffff,
    0xfffff5fffffffff7,
    0xffffffff16fd3fff,
    0xfff7ffffffcff1ff,
    0xff5ffe74fdbf5a4e,
    0x51f85221060071c2,
    0x2585821048210420,
    0xf89c708be7ffffff,
    0x8bfffffe1fffe7f8,
    0x522107e2ffc22f87,
    0xfffffe2fffe2f81e,
    0x108be1ffffff81c7,
    0xf8be3fffe1f84224,
    0x07e2fffe2f8422f9,
    0xfe210422f896120b,
    0xe1ffc01489410984,
    0x108841f85a2117e2,
    0xffc2050522304221,
    0x0422f8bff09be1ff,
    0xcc1fffffffffffff,
    0xe1f87ff007e2ffc2,
    0x0ffda2f97fffffe2,
    0xfa3ff08be1ffc41f,
    0xfc45f8be1288c1f9,
    0x3ff107e2ffc22fff,
    0xffffc2200462f89e,
    0x108be1ffc41f8bff,
    0xffc4308041f87ff1,
    0x060071c22ffd82f8,
    0x46210420ffffffff,
    0xe3fffffffde1f8bf,
    0xffffe3ffffff87e2,
    0xfffe0ffc22f87e01,
    0x0422ffffffffe1ff,
    0xfffffd61f8bfffff,
    0xe1f8522407e2ffff,
    0xff85a2f97e2fffe2,
    0xfa3ff0896160841f,
    0xfdc7f8bff083e1ff,
    0xda2f958258422505,
    0x22307e200422ffff,
    0xffa3e1fffe1ffd01,
    0xf8be10a041ffffff,
    0x93e2fffe2ffc82f8,
    0x7e211022f804108b,
    0xe1fffe1f8045f8be,
    0x128841f87ff00482,
    0x10420ffc22f9fe01,
    0x0422ffc45f884120,
    0x8010884108be1088,
    0xc1f84a2104201102,
    0x2104221046210420,
  ]

private def ntD6 : ℕ :=
  ntJoin64 [
    0xfffffff1ffffffff,
    0xfffffff0f11111f1,
    0xfffff1fffff1fff2,
    0xf1ff11f1ff11ffff,
    0xfffffff2fffffff1,
    0xffffff02f2fffff0,
    0xfffff2f1fff2ff22,
    0xf0f00000f8133611,
    0x1161161454152922,
    0xf41143f1fffff4ff,
    0xfff9fff2f61356f3,
    0xff86f8fffff5fff4,
    0xf11861f8fffff122,
    0xf4f3fff9f76517f6,
    0xfff4f754f2f44575,
    0xf41417f6ff111518,
    0x81348737f61641f4,
    0xff11161518955663,
    0xf6ff81f4ff18ffff,
    0xfffffff5f6ff11f4,
    0xff11ff27f2fffff5,
    0xf1ff77f8ff85ff52,
    0xf5f52527f1ff49f3,
    0xff86ffffff811114,
    0xf21943f9ff56f4ff,
    0xff611118f2ff4602,
    0x2272ff25f5161811,
    0xfffffff3ffffff09,
    0xf2fffff2fffff3f4,
    0xfff3ff54f8f34373,
    0xfffffff6ffffff25,
    0xf8fffff5f71518f7,
    0xfffff727f2f5fff6,
    0xf1ff78272565ff02,
    0xf2ff33f8ff07f205,
    0x0556070427f63374,
    0xfffff2f7fff8ff28,
    0xf6f88076fffff2f6,
    0xfff4ff28f5f48295,
    0xf15661f6fffaf152,
    0xf5f82345f6ff1124,
    0x3a11ff52f0f34373,
    0xff52f73826339645,
    0x72f55607f3034531,
    0x6083485267050700,
  ]

private def ntLabel5 (s : List ℕ) : ℕ := (ntL5 >>> (4 * ntLehmer s)) % 16
private def ntDistance5 (s : List ℕ) : ℕ := (ntD5 >>> (4 * ntLehmer s)) % 16
private def ntLabel6 (s : List ℕ) : ℕ := (ntL6 >>> (5 * ntLehmer s)) % 32
private def ntDistance6 (s : List ℕ) : ℕ := (ntD6 >>> (4 * ntLehmer s)) % 16

private def ntClassOk (n m : ℕ) (reps : List (List ℕ))
    (label distance : List ℕ → ℕ) (s : List ℕ) : Bool :=
  let l := label s
  let d := distance s
  (!ntHasPatB (ntQuads n) s || l < m) &&
    (ntNbrs (ntQuads n) s).all (fun t => label t == l) &&
    (l ≥ m || d < 15 && if d = 0 then s == reps.getD l []
      else (ntNbrs (ntQuads n) s).any fun t => distance t + 1 == d)

-- These finite certificates are evaluated by the kernel.
set_option maxRecDepth 100000 in
-- Kernel evaluation over the 120 codes of `S₅` needs extra recursion depth.
private theorem ntCertificate5 :
    (List.permutations' (List.range 5)).all
      (ntClassOk 5 9 ntRepCodes5 ntLabel5 ntDistance5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
-- Kernel evaluation over the 720 codes of `S₆` needs extra recursion depth.
private theorem ntCertificate6 :
    (List.permutations' (List.range 6)).all
      (ntClassOk 6 26 ntRepCodes6 ntLabel6 ntDistance6) = true := by
  decide +kernel

private lemma ntRepCode5_mem (k : Fin 9) :
    ntRepCodes5.getD k.val [] ∈ List.permutations' (List.range 5) := by
  fin_cases k <;> decide

set_option maxRecDepth 100000 in
-- Deciding membership among the 720 codes of `S₆` needs extra recursion depth.
private lemma ntRepCode6_mem (k : Fin 26) :
    ntRepCodes6.getD k.val [] ∈ List.permutations' (List.range 6) := by
  fin_cases k <;> decide

private noncomputable def ntRep5 (k : Fin 9) : Equiv.Perm (Fin 5) :=
  ntPermOfCode (ntRepCodes5.getD k.val []) (ntRepCode5_mem k)

private noncomputable def ntRep6 (k : Fin 26) : Equiv.Perm (Fin 6) :=
  ntPermOfCode (ntRepCodes6.getD k.val []) (ntRepCode6_mem k)

private lemma ntCode_rep5 (k : Fin 9) :
    ntCode (ntRep5 k) = ntRepCodes5.getD k.val [] :=
  ntCode_permOfCode _ _

private lemma ntCode_rep6 (k : Fin 26) :
    ntCode (ntRep6 k) = ntRepCodes6.getD k.val [] :=
  ntCode_permOfCode _ _

private lemma ntLabel_rep5 (k : Fin 9) :
    ntLabel5 (ntCode (ntRep5 k)) = k.val := by
  rw [ntCode_rep5]
  fin_cases k <;> decide

set_option maxRecDepth 100000 in
-- Evaluating the `S₆` label table needs extra recursion depth.
private lemma ntLabel_rep6 (k : Fin 26) :
    ntLabel6 (ntCode (ntRep6 k)) = k.val := by
  rw [ntCode_rep6]
  fin_cases k <;> decide

private lemma ntRep5_pat (k : Fin 9) : ntPat 5 (ntRep5 k) := by
  apply ntHasPatB_sound
  rw [ntCode_rep5]
  fin_cases k <;> decide

set_option maxRecDepth 100000 in
-- Evaluating the pattern test on the 26 `S₆` representatives needs extra recursion depth.
private lemma ntRep6_pat (k : Fin 26) : ntPat 6 (ntRep6 k) := by
  apply ntHasPatB_sound
  rw [ntCode_rep6]
  fin_cases k <;> decide

private lemma ntClassOk_parts (n m : ℕ) (reps : List (List ℕ))
    (label distance : List ℕ → ℕ) {s : List ℕ}
    (h : ntClassOk n m reps label distance s = true) :
    (!ntHasPatB (ntQuads n) s || label s < m) = true ∧
      (ntNbrs (ntQuads n) s).all (fun t => label t == label s) = true ∧
      (label s ≥ m || distance s < 15 &&
        if distance s = 0 then s == reps.getD (label s) []
        else (ntNbrs (ntQuads n) s).any fun t =>
          distance t + 1 == distance s) = true := by
  dsimp only [ntClassOk] at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private lemma ntClassOk_code {n m : ℕ} {reps : List (List ℕ)}
    {label distance : List ℕ → ℕ}
    (hcert : (List.permutations' (List.range n)).all
      (ntClassOk n m reps label distance) = true)
    (σ : Equiv.Perm (Fin n)) :
    ntClassOk n m reps label distance (ntCode σ) = true :=
  (List.all_eq_true.mp hcert) _ (ntCode_mem_permutations' σ)

private lemma ntPat_label_lt {n m : ℕ} {reps : List (List ℕ)}
    {label distance : List ℕ → ℕ}
    (hcert : (List.permutations' (List.range n)).all
      (ntClassOk n m reps label distance) = true)
    {σ : Equiv.Perm (Fin n)} (hσ : ntPat n σ) : label (ntCode σ) < m := by
  have hparts := ntClassOk_parts n m reps label distance
    (ntClassOk_code hcert σ)
  have hpat := ntHasPatB_of_pat hσ
  rw [hpat] at hparts
  simpa only [Bool.not_true, Bool.false_or, decide_eq_true_eq] using hparts.1

private lemma ntMove_label_eq {n m : ℕ} {reps : List (List ℕ)}
    {label distance : List ℕ → ℕ}
    (hcert : (List.permutations' (List.range n)).all
      (ntClassOk n m reps label distance) = true)
    {σ τ : Equiv.Perm (Fin n)} (h : ntMove n σ τ) :
    label (ntCode σ) = label (ntCode τ) := by
  have hparts := ntClassOk_parts n m reps label distance
    (ntClassOk_code hcert σ)
  have hlabel := (List.all_eq_true.mp hparts.2.1) (ntCode τ)
    (ntMove_code_mem_nbrs h)
  exact (beq_iff_eq.mp hlabel).symm

private lemma ntEqvGen_label_eq {n m : ℕ} {reps : List (List ℕ)}
    {label distance : List ℕ → ℕ}
    (hcert : (List.permutations' (List.range n)).all
      (ntClassOk n m reps label distance) = true)
    {σ τ : Equiv.Perm (Fin n)} (h : Relation.EqvGen (ntMove n) σ τ) :
    label (ntCode σ) = label (ntCode τ) := by
  induction h with
  | rel a b hab => exact ntMove_label_eq hcert hab
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma ntDistance_reaches_aux {n m : ℕ} {reps : List (List ℕ)}
    {label distance : List ℕ → ℕ} (rep : Fin m → Equiv.Perm (Fin n))
    (hcode : ∀ k, ntCode (rep k) = reps.getD k.val [])
    (hcert : (List.permutations' (List.range n)).all
      (ntClassOk n m reps label distance) = true) (d : ℕ) :
    ∀ (σ : Equiv.Perm (Fin n)) (k : Fin m),
      label (ntCode σ) = k.val → distance (ntCode σ) = d →
        Relation.EqvGen (ntMove n) σ (rep k) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro σ k hlabel hdist
      have hparts := ntClassOk_parts n m reps label distance
        (ntClassOk_code hcert σ)
      have hthird := hparts.2.2
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hthird
      rw [hlabel, hdist] at hthird
      obtain ⟨hdsmall, hbranch⟩ : d < 15 ∧
          (if d = 0 then ntCode σ == reps.getD k.val []
            else (ntNbrs (ntQuads n) (ntCode σ)).any fun t =>
              distance t + 1 == d) = true := by
        rcases hthird with hlarge | hsmall
        · omega
        · exact hsmall
      by_cases hd0 : d = 0
      · rw [ite_eq_left hd0] at hbranch
        have hroot : ntCode σ = reps.getD k.val [] := beq_iff_eq.mp hbranch
        have hσ : σ = rep k := ntCode_injective (hroot.trans (hcode k).symm)
        rw [hσ]
        exact Relation.EqvGen.refl _
      · rw [ite_eq_right hd0] at hbranch
        rw [List.any_eq_true] at hbranch
        obtain ⟨t, ht, htd⟩ := hbranch
        rw [beq_iff_eq] at htd
        obtain ⟨τ, hτcode, hmove⟩ := ntNbrs_sound ht
        have hτlabelRaw := (List.all_eq_true.mp hparts.2.1) t ht
        have hτlabel : label (ntCode τ) = k.val := by
          rw [hτcode]
          exact (beq_iff_eq.mp hτlabelRaw).trans hlabel
        have hτdist : distance (ntCode τ) < d := by
          rw [hτcode]
          omega
        have hτreach := ih (distance (ntCode τ)) hτdist τ k hτlabel rfl
        have hστ : Relation.EqvGen (ntMove n) σ τ := by
          rcases hmove with hmove | hmove
          · exact Relation.EqvGen.rel _ _ hmove
          · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hmove)
        exact Relation.EqvGen.trans _ _ _ hστ hτreach

private lemma ntDistance_reaches {n m : ℕ} {reps : List (List ℕ)}
    {label distance : List ℕ → ℕ} (rep : Fin m → Equiv.Perm (Fin n))
    (hcode : ∀ k, ntCode (rep k) = reps.getD k.val [])
    (hcert : (List.permutations' (List.range n)).all
      (ntClassOk n m reps label distance) = true)
    (σ : Equiv.Perm (Fin n)) (k : Fin m)
    (hlabel : label (ntCode σ) = k.val) :
    Relation.EqvGen (ntMove n) σ (rep k) :=
  ntDistance_reaches_aux rep hcode hcert (distance (ntCode σ)) σ k hlabel rfl

/-- A pattern occurrence yields a move out of or into the permutation. -/
private lemma ntPat_move {n : ℕ} {σ : Equiv.Perm (Fin n)} (h : ntPat n σ) :
    ∃ y, ntMove n σ y ∨ ntMove n y σ := by
  rcases h with ⟨i1, i2, i3, i4, h12, h23, h34, s12, s23, s34⟩ |
    ⟨i1, i2, i3, i4, h12, h23, h34, s31, s42, s13⟩
  · exact ⟨_, Or.inl (ntMove_of_1234 h12 h23 h34 s12 s23 s34)⟩
  · exact ⟨_, Or.inr (ntMove_of_3412 h12 h23 h34 s31 s42 s13)⟩

private def ntD7 : ℕ :=
  ntJoin64 [
    0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff,
    0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff,
    0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff,
    0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff,
    0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff,
    0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff,
    0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff,
    0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff,
    0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff,
    0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff,
    0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff,
    0xffffffffffffffff, 0xf6f665f7f633f5f2, 0x44632266f7f354f5, 0xff55f5f644354444,
    0xf5f355f1f655f6f3, 0x44445522f5f544f5, 0xf454f5f445445444, 0xf564446545223453,
    0x44225446f6f645f3, 0xff55f4f646556622, 0xf6ff56fffffff6ff, 0xfff6fffff3f645f6,
    0xff76f5fffff6fff7, 0xf5f454f6fffff5ff, 0xf7f6fff7f56642f6, 0xfff7f567fff67465,
    0xf5f455f5f633f5f2, 0x46434444f2f655f6, 0xff55f2f785646556, 0xf6f546f3ff84f7ff,
    0xfff5fff4f4f545f5, 0xff55f6f7f6f6fff5, 0xf66466f4ff74f666, 0xf7f26673f5f555f5,
    0xf655f4f544445455, 0xf5f444f4ff64f5ff, 0xff755565f5f544f4, 0xff66f6f7f7766653,
    0xf7f655f6fffff7f5, 0xf5fffff6f67544f5, 0xfff5f655f3f55555, 0xf6f665f1f654f5f5,
    0x54555522f6f644f6, 0xfffff6f7f6f6fff5, 0xf5f665f5f756f5ff, 0xf6f533f6f1f656f6,
    0xf575f1f675f53355, 0xf767f6f6fff5f753, 0xf7f53565f5555575, 0x4466656665f66444,
    0xf54456f4fff5f566, 0xf7f46653f4555566, 0x7733f666fff55655, 0xf565767566335554,
    0x55f36574f6654333, 0x6666554555665544, 0xf6f455f5f544f5f5, 0x22f66664f3f544f5,
    0xff55f3f567556655, 0xf5f433f5f711f4f8, 0x6f446555f5f444f5, 0xf666f4f655555644,
    0x6322446344464455, 0x64445522f5f555f4, 0xf644f5f522445565, 0xf3f544f5ff55f3f5,
    0x76556655f5f533f5, 0xf611f6f4f6554455, 0xf5f444f5f466f4f6, 0x6546555463226663,
    0x4456445554445522, 0xf4f422f4ff67f4f8, 0x5f545655f4f622f4, 0xff76f6f5f5665555,
    0xf4ff6ff4fff6ffff, 0xfffffff5f4ff67f4, 0xff76fff7f3fffff5, 0xf4ff55f4ff55ff33,
    0xf5f533f5f4f544f5, 0xff66f4f567556655, 0xf4f444f4ff66f5f5, 0x76666655f4ff56f5,
    0xf755fff6f3766676, 0xf5ff77f5ff77fff5, 0xf5fffff6f4ff65f5, 0xff76ff33f5f65565,
    0xf6f455f5ff11f6f5, 0x53645555f5f455f4, 0xff11f5f653556555, 0xf5ff55f4f633fff6,
    0xf5ff76f5f5f711f6, 0xf511f7f5f4f76565, 0xffff75f5ff75ff66, 0xf3f56544f566f4f6,
    0xff56553355553355, 0xf55564f6ff755533, 0x55553355f6ff6555, 0x6676ff55f6f63364,
    0xf733556633656744, 0x65f533f6f4335574, 0x3355655565655565, 0xf6f5f4f3ff55f4f6,
    0x56554642f2f665f4, 0xff66f4f655455445, 0xf4ff45f5ff64ffff, 0xff761176f4f756f5,
    0xf566f7f6765567f5, 0x5444555466556655, 0x75446563f3f564f5, 0xf655f3f446555244,
    0xf2f665f4ff66f4f5, 0x65624555f4f645f5, 0xff54f5ffff661166, 0xf4f556f4f566f6f6,
    0x665f765355564554, 0x6655655555565543, 0xf6f266f4ff55f4f5, 0x55444564f6f245f4,
    0xff55f4f655245544, 0xf2ff55f2f755fff4, 0xf5766611f5f655f5, 0xf555f5f376f55575,
    0x6465536444336654, 0x53534365f4ff54f5, 0xff55ffffff5567f5, 0xf4f656f4ff65f6ff,
    0xff5f7655f4ff45f4, 0xf744fff5f5f55375, 0xfffffffffffffff6, 0xf6fffffffffff5f6,
    0xfff5ff66f5f57555, 0xf5ff65f5ff56fff3, 0xf7761175f5f645f5, 0xff55f5f3f6661165,
    0xf2ff55f2f555fff6, 0xf5765511fff3f6f5, 0xf375f5f565f55555, 0xfffff3f5fff3ff56,
    0xf5f36344ffff55f6, 0xff55ff77f3765555, 0xf66555f5ff55f656, 0xf3756575f5ff6564,
    0x5355ff66f5755553, 0xff56f36366533555, 0x55f36364f5655655, 0x6535535564f56465,
    0xffff66f6ff66ffff, 0xff555566f6f622f4, 0xff44f6ffff456664, 0xf3ff44f5f655fff6,
    0xf3665565fffffff7, 0xfffffff5f3fffff6, 0x5565426566557611, 0x75f43355f5f533f5,
    0xf633f6f444454444, 0xf4f622f5ff44f4ff, 0xff466654f4f544f3, 0xf755f6f6f3655564,
    0xf6f545f5fffff6f5, 0xf3f6fff65555f455, 0x6654671166423355, 0xf4f446f2ff45f6f7,
    0x55545553f4f246f2, 0xf766f6f455555533, 0xf4ff65f4ff44fff7, 0xf5755553f4ff67f4,
    0xf556fff3f5ff55f5, 0x4f55552454557656, 0x11555555f2ff44f5, 0xf755fff6f3456554,
    0xf2f644f4f455f2f6, 0x53465533f4f622f6, 0xf522f7f3f5643365, 0xfff5f5f5f565f5f5,
    0x65f75555f4335542, 0x3355555555755511, 0xfffffff6fffffff5, 0xf6fffff5f7f6f5f7,
    0xfffff7f3f6f5fff6, 0xffff77f6f555fff7, 0xf3ff33f5fff3f6f5, 0xf555f6f544f63344,
    0xfffffff7fff5fff5, 0xf6f55f66fffff3f6, 0xfff6ff57f3f67355, 0xf65543f5fff5f656,
    0xf3f57355f4ff6554, 0x5555ff33f6f73333, 0xff56f35556554444, 0x44f55555f5733355,
    0x6333644464634365, 0xfffffff7fffffff6, 0xf5fffff6f5f465f4, 0xfffff5f7f6f6fff5,
    0xf6ff55f6f633fff6, 0xf5ff75f6fff7f6f6, 0xf633f5f564f65635, 0xfffff5f5fff5ff55,
    0xf3f55544f5f555f5, 0xf466f4f665f66554, 0xf5f465f4fffff5f7, 0xf6f5fff3f5f555f6,
    0xf633f6f6f5f676f6, 0xf5f576f5f633f5f4, 0x74f36655f66544f5, 0xfff5f676f3f56644,
    0xf5f5f6f6ff57f5f3, 0x67555565f5f644f6, 0xf565f5f356555555, 0xf6ff55f5f755ffff,
    0xf6ff33f5f7f356f6, 0xf355f5f565f53355, 0xf4ff65336555ff33, 0xf6f53544ffff55f6,
    0xf633fff5f3775675, 0xf6f455f4f633f5f6, 0x63655555f4f555f4, 0xf355f5f564575553,
    0xfff6f3f3f553f7f4, 0xf6f63364ff77f365, 0x3373555533f55555, 0xfff3f7f6f633f5f4,
    0x65f56655f6f344f5, 0xf633f5f555555535, 0xf4f655f3f655f5f5, 0x65536564f6f565f6,
    0xf555f4f465f65465, 0xf576645533443333, 0x64643365fffffff5, 0xfff7fff5f6f75f44,
    0xf55577f5fff5f555, 0xf6f55544f7ff55f7, 0x7555ff66f5f56566, 0xff55f675f5554444,
    0x66f66665f5556655, 0x5f56656644666664, 0xfffffff6fff7fff5, 0xf4f75f75f65556f4,
    0xfff5f676f5f56733, 0xf4ff64f57765ff55, 0xf6f63354ff76f576, 0xf556564435f53365,
    0xf46733755f665355, 0x55655455f6666561, 0x4456445554555522, 0xf65545f4fff6f676,
    0xf5f56533f4666555, 0x6664f555f6f43354, 0xf166556655666144, 0x55f53365f5553374,
    0x5544355534555555, 0xf65455f5ff116666, 0x53635555f5655476, 0x5611455453336555,
    0xf5ff55445533ff66, 0xfff55555f5561155, 0x6611355555f35364, 0xf565753365555353,
    0x65644444f5ff6355, 0x6656ff33f5761155, 0x755533f575556433, 0x5565115572335552,
    0x3355554455555511, 0xff33f55533336655, 0x64f555f6f5333355, 0x3333554454634365,
    0xff77f36555665355, 0x55f5335445545375, 0xf555355533553354, 0x3364753364555354,
    0x6533335465556455, 0x4544555544643365, 0xf555545555545544, 0x65f44466f3755576,
    0x5544536534555445, 0x316555555f563155, 0x6555444455451155, 0x4611364555534366,
    0x5554545544334454, 0x66655544f3444431, 0x4445444555655600,
  ]

private def ntDist7 (s : List ℕ) : ℕ := (ntD7 >>> (4 * ntLehmer s)) % 16

/-- The Lehmer rank depends only on relative order: a strictly monotone `f` does not change it. -/
private lemma ntLehmer_map {f : ℕ → ℕ} (hf : StrictMono f) (s : List ℕ) :
    ntLehmer (s.map f) = ntLehmer s := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    simp [ntLehmer, List.countP_map, Function.comp_def, hf.lt_iff_lt, ih]

/-- Raising every value at least `v` by one, which frees the value `v`, is strictly monotone. -/
private lemma ntStrictMono_raise (v : ℕ) :
    StrictMono fun x : ℕ => if x < v then x else x + 1 := by
  intro x y hxy
  dsimp only
  split_ifs <;> omega

private def ntInsertCodeZero (v : ℕ) (s : List ℕ) : List ℕ :=
  v :: s.map fun x => if x < v then x else x + 1

private lemma ntCode_ins_zero (v : Fin 8) (ρ : Equiv.Perm (Fin 7)) :
    ntCode (ntIns 0 v ρ) = ntInsertCodeZero v.val (ntCode ρ) := by
  unfold ntCode ntInsertCodeZero
  rw [List.ofFn_succ, ntIns_apply_same]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    have hi : i < 7 := by simpa using hi₂
    let I : Fin 7 := ⟨i, hi⟩
    simp only [List.getElem_map, List.getElem_ofFn]
    have hpos : (Fin.succ I : Fin 8) = (0 : Fin 8).succAbove I := by
      apply Fin.ext
      simp
    rw [hpos, ntIns_apply_succAbove, ntSuccAbove_val]

/-- Insert the value `v : Fin 8` at position `y : Fin 8` into a permutation `ρ` of `Fin 7`. Then
erasing position `y` from the code of the result leaves the code of `ρ` with every value at least
`v` raised by one. -/
private lemma ntCode_ins_eraseIdx (y v : Fin 8) (ρ : Equiv.Perm (Fin 7)) :
    (ntCode (ntIns y v ρ)).eraseIdx y.val =
      (ntCode ρ).map fun x => if x < v.val then x else x + 1 := by
  apply List.ext_getElem
  · simp [ntCode, List.length_eraseIdx, y.is_lt]
  · intro i hi₁ hi₂
    have hi : i < 7 := by simpa [ntCode] using hi₂
    let I : Fin 7 := ⟨i, hi⟩
    have hval : (ntIns y v ρ (y.succAbove I)).val =
        if (ρ I).val < v.val then (ρ I).val else (ρ I).val + 1 := by
      rw [ntIns_apply_succAbove, ntSuccAbove_val]
    have hpos := ntSuccAbove_val y I
    rw [List.getElem_eraseIdx]
    simp only [List.getElem_map, ntCode, List.getElem_ofFn]
    rw [← hval]
    split_ifs with hiy <;>
    · congr 2
      apply Fin.ext
      simp [hpos, I, hiy]

/-- For all `v`, `y` and `s`: after `v` is inserted in front of `s`, erasing position `y + 1`
gives a word with the same table distance as `v` in front of `s` with position `y` erased. -/
private lemma ntDist7_delete_succ (v y : ℕ) (s : List ℕ) :
    ntDist7 ((ntInsertCodeZero v s).eraseIdx (y + 1)) = ntDist7 (v :: s.eraseIdx y) := by
  have hv (x : ℕ) : (if x < v then x else x + 1) < v ↔ x < v := by
    split_ifs <;> omega
  simp only [ntDist7, ntLehmer, ntInsertCodeZero, List.eraseIdx_cons_succ, List.eraseIdx_map,
    ntLehmer_map (ntStrictMono_raise v), List.countP_map, List.length_map, Function.comp_def, hv]

private def ntOk7 (s : List ℕ) : Bool :=
  let d := ntDist7 s
  let q := ntQuads 7
  (d < 15 || !ntIsGB 7 q s) &&
    (d ≥ 15 || if d = 0 then
      (s == List.range 7 || s == (List.range 5 ++ [6, 5]))
    else (ntNbrs q s).any fun t => ntDist7 t + 1 == d)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
-- Kernel reduction over all 5,040 codes needs extra depth and heartbeats.
private theorem ntCertificate7 :
    (List.permutations' (List.range 7)).all ntOk7 = true := by
  decide +kernel

private lemma ntCode_even7 : ntCode (ntEven 7) = List.range 7 := by
  decide

private lemma ntCode_odd5 : ntCode (ntOdd 5) = List.range 5 ++ [6, 5] := by
  decide

private lemma ntDist7_reaches_aux (d : ℕ) :
    ∀ σ : Equiv.Perm (Fin 7), ntDist7 (ntCode σ) = d → d < 15 →
      Relation.EqvGen (ntMove 7) σ (ntEven 7) ∨
        Relation.EqvGen (ntMove 7) σ (ntOdd 5) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro σ hdist hd
      have hok := (List.all_eq_true.mp ntCertificate7) (ntCode σ)
        (ntCode_mem_permutations' σ)
      dsimp only [ntOk7] at hok
      rw [Bool.and_eq_true, hdist, Bool.or_eq_true (decide (d ≥ 15))] at hok
      have hnext := hok.2.resolve_left (by simpa only [decide_eq_true_eq] using hd.not_ge)
      by_cases hd0 : d = 0
      · rw [ite_eq_left hd0] at hnext
        simp only [Bool.or_eq_true, beq_iff_eq] at hnext
        rcases hnext with heven | hodd
        · have hσ : σ = ntEven 7 := ntCode_injective (heven.trans ntCode_even7.symm)
          rw [hσ]
          exact Or.inl (Relation.EqvGen.refl _)
        · have hσ : σ = ntOdd 5 := ntCode_injective (hodd.trans ntCode_odd5.symm)
          rw [hσ]
          exact Or.inr (Relation.EqvGen.refl _)
      · rw [ite_eq_right hd0, List.any_eq_true] at hnext
        obtain ⟨t, ht, htd⟩ := hnext
        rw [beq_iff_eq] at htd
        obtain ⟨τ, hτcode, hmove⟩ := ntNbrs_sound ht
        have hτd : ntDist7 (ntCode τ) < d := by
          rw [hτcode]
          omega
        have hτreach := ih (ntDist7 (ntCode τ)) hτd τ rfl (hτd.trans hd)
        have hστ : Relation.EqvGen (ntMove 7) σ τ := by
          rcases hmove with hmove | hmove
          · exact Relation.EqvGen.rel _ _ hmove
          · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hmove)
        rcases hτreach with heven | hodd
        · exact Or.inl (Relation.EqvGen.trans _ _ _ hστ heven)
        · exact Or.inr (Relation.EqvGen.trans _ _ _ hστ hodd)

private lemma ntDist7_reaches (σ : Equiv.Perm (Fin 7))
    (hσ : ntDist7 (ntCode σ) < 15) :
    Relation.EqvGen (ntMove 7) σ (ntEven 7) ∨
      Relation.EqvGen (ntMove 7) σ (ntOdd 5) :=
  ntDist7_reaches_aux (ntDist7 (ntCode σ)) σ rfl hσ

private lemma ntG7_of_eqvGen {σ τ : Equiv.Perm (Fin 7)}
    (hτ : τ ∈ ntG 6) (hστ : Relation.EqvGen (ntMove 7) σ τ) : σ ∈ ntG 6 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (ntClosed_mem (ntE_closed (m := 5)) hστ).2 hτ.1
  · let P : Set (Equiv.Perm (Fin 7)) := {π | ntPat 7 π}
    have hP : ∀ x ∈ P, ∀ y, (ntMove 7 x y ∨ ntMove 7 y x) → y ∈ P := by
      intro x _ y hxy
      exact ntMove_pat (Or.symm hxy)
    exact (ntClosed_mem hP hστ).2 hτ.2.1
  · intro j hj hσK
    by_cases hj0 : j = 0
    · subst j
      rw [ntK_zero_empty hj] at hσK
      exact hσK
    · have hj1 : 1 ≤ j := by omega
      have hK : ∀ x ∈ ntK 7 j hj, ∀ y,
          (ntMove 7 x y ∨ ntMove 7 y x) → y ∈ ntK 7 j hj := by
        intro x hx y hxy
        exact ntK_closed hj hx hxy
      have hτK : τ ∈ ntK 7 j hj :=
        (ntClosed_mem hK hστ).1 hσK
      exact hτ.2.2 j hj hτK

private lemma ntDist7_lt_memG (σ : Equiv.Perm (Fin 7))
    (hσ : ntDist7 (ntCode σ) < 15) : σ ∈ ntG 6 := by
  rcases ntDist7_reaches σ hσ with heven | hodd
  · exact ntG7_of_eqvGen (ntEven_memG (m := 5) (by omega)) heven
  · exact ntG7_of_eqvGen (ntOdd_memG (m := 5) (by omega)) hodd


/-- The `S_5` count. -/
private lemma ntSmall5 : ntncl (ntMove 5) Set.univ = 9 := by
  apply ntNcl_eq_of_reps (x := ntRep5)
  · intro k
    simp
  · intro k
    exact (ntNcl_nontrivial_iff (fun _ _ h => ntMove_ne h)).2
      (ntPat_move (ntRep5_pat k))
  · intro k l hkl hrel
    have hlabel := ntEqvGen_label_eq ntCertificate5 hrel
    rw [ntLabel_rep5, ntLabel_rep5] at hlabel
    exact hkl (Fin.ext hlabel)
  · intro z _ hnontrivial
    obtain ⟨w, hstep⟩ :=
      (ntNcl_nontrivial_iff (fun _ _ h => ntMove_ne h)).1 hnontrivial
    have hpat : ntPat 5 z := ntMove_pat hstep
    have hlt : ntLabel5 (ntCode z) < 9 := ntPat_label_lt ntCertificate5 hpat
    let k : Fin 9 := ⟨ntLabel5 (ntCode z), hlt⟩
    refine ⟨k, ntDistance_reaches ntRep5 ntCode_rep5 ntCertificate5 z k ?_⟩
    rfl

/-- The `S_6` count. -/
private lemma ntSmall6 : ntncl (ntMove 6) Set.univ = 26 := by
  apply ntNcl_eq_of_reps (x := ntRep6)
  · intro k
    simp
  · intro k
    exact (ntNcl_nontrivial_iff (fun _ _ h => ntMove_ne h)).2
      (ntPat_move (ntRep6_pat k))
  · intro k l hkl hrel
    have hlabel := ntEqvGen_label_eq ntCertificate6 hrel
    rw [ntLabel_rep6, ntLabel_rep6] at hlabel
    exact hkl (Fin.ext hlabel)
  · intro z _ hnontrivial
    obtain ⟨w, hstep⟩ :=
      (ntNcl_nontrivial_iff (fun _ _ h => ntMove_ne h)).1 hnontrivial
    have hpat : ntPat 6 z := ntMove_pat hstep
    have hlt : ntLabel6 (ntCode z) < 26 := ntPat_label_lt ntCertificate6 hpat
    let k : Fin 26 := ⟨ntLabel6 (ntCode z), hlt⟩
    refine ⟨k, ntDistance_reaches ntRep6 ntCode_rep6 ntCertificate6 z k ?_⟩
    rfl

/-- Every generic element of `S_7` reaches a reference permutation. -/
private lemma ntSmall7 {σ : Equiv.Perm (Fin 7)} (hσ : σ ∈ ntG 6) :
    Relation.EqvGen (ntMove 7) σ (ntEven 7) ∨
      Relation.EqvGen (ntMove 7) σ (ntOdd 5) := by
  have hok := (List.all_eq_true.mp ntCertificate7) (ntCode σ)
    (ntCode_mem_permutations' σ)
  have hG := ntIsGB_of_memG7 hσ
  dsimp only [ntOk7] at hok
  rw [Bool.and_eq_true] at hok
  have hlt : ntDist7 (ntCode σ) < 15 := by
    have hfirst := hok.1
    change (ntDist7 (ntCode σ) < 15 || !ntIsGB 7 (ntQuads 7) (ntCode σ)) =
      true at hfirst
    rw [hG] at hfirst
    simpa only [Bool.not_true, Bool.or_false, decide_eq_true_eq] using hfirst
  exact ntDist7_reaches σ hlt

/-- The deletion test for the word that inserts `v` in front of `s`: erasing position `0` or some
position `y + 1` with `y < 7` gives a word at table distance less than `15`, or the word fails the
generic test for `S₈`. -/
private def ntDeletionSliceOk (v : ℕ) (s : List ℕ) : Bool :=
  ntDist7 s < 15 || ((List.range 7).any fun y => ntDist7 (v :: s.eraseIdx y) < 15) ||
    !ntIsGB 8 (ntQuads 8) (ntInsertCodeZero v s)

private theorem ntDeletionCertificate0 :
    (List.permutations' (List.range 7)).all (ntDeletionSliceOk 0) = true := by
  decide +kernel

private theorem ntDeletionCertificate1 :
    (List.permutations' (List.range 7)).all (ntDeletionSliceOk 1) = true := by
  decide +kernel

private theorem ntDeletionCertificate2 :
    (List.permutations' (List.range 7)).all (ntDeletionSliceOk 2) = true := by
  decide +kernel

private theorem ntDeletionCertificate3 :
    (List.permutations' (List.range 7)).all (ntDeletionSliceOk 3) = true := by
  decide +kernel

private theorem ntDeletionCertificate4 :
    (List.permutations' (List.range 7)).all (ntDeletionSliceOk 4) = true := by
  decide +kernel

private theorem ntDeletionCertificate5 :
    (List.permutations' (List.range 7)).all (ntDeletionSliceOk 5) = true := by
  decide +kernel

private theorem ntDeletionCertificate6 :
    (List.permutations' (List.range 7)).all (ntDeletionSliceOk 6) = true := by
  decide +kernel

private lemma ntDeletionCertificate (v : Fin 7) :
    (List.permutations' (List.range 7)).all (ntDeletionSliceOk v.val) = true := by
  fin_cases v
  exacts [ntDeletionCertificate0, ntDeletionCertificate1, ntDeletionCertificate2,
    ntDeletionCertificate3, ntDeletionCertificate4, ntDeletionCertificate5,
    ntDeletionCertificate6]

/-- Deletion: every generic element is an insertion of a smaller generic one. -/
private lemma ntDeletion {k : ℕ} (hk : 6 ≤ k) {σ : Equiv.Perm (Fin (k + 2))}
    (hσ : σ ∈ ntG (k + 1)) :
    ∃ y : Fin (k + 2), ∃ ρ ∈ ntG k, σ = ntIns y (σ y) ρ := by
  by_cases h : k = 6
  · subst k
    have hvne : (σ 0).val ≠ 7 := by
      intro hv
      apply hσ.1.1
      apply Fin.ext
      simpa using hv
    have hvlt : (σ 0).val < 7 := by
      have := (σ 0).is_lt
      omega
    let v : Fin 7 := ⟨(σ 0).val, hvlt⟩
    obtain ⟨ρ, hσρ⟩ := ntIns_exists 0 (σ 0) σ rfl
    have hok := (List.all_eq_true.mp (ntDeletionCertificate v)) (ntCode ρ)
      (ntCode_mem_permutations' ρ)
    have hfull : ntInsertCodeZero v.val (ntCode ρ) = ntCode σ := by
      rw [hσρ, ntCode_ins_zero]
    simp only [ntDeletionSliceOk, ← ntDist7_delete_succ, hfull, ntIsGB_of_memG8 hσ, Bool.not_true,
      Bool.or_false, Bool.or_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq] at hok
    rcases hok with hdist | ⟨y, hy, hdist⟩
    · exact ⟨0, ρ, ntDist7_lt_memG ρ hdist, hσρ⟩
    · let Y : Fin 8 := ⟨y + 1, by omega⟩
      obtain ⟨τ, hστ⟩ := ntIns_exists Y (σ Y) σ rfl
      refine ⟨Y, τ, ntDist7_lt_memG τ ?_, hστ⟩
      rwa [hστ, ntCode_ins_eraseIdx Y (σ Y) τ, ntDist7,
        ntLehmer_map (ntStrictMono_raise _)] at hdist
  · exact ntDeletion_large (by omega) hσ

/-- Every generic element reaches a reference permutation. -/
private lemma ntG_two (m : ℕ) {σ : Equiv.Perm (Fin (m + 7))}
    (hσ : σ ∈ ntG (m + 6)) :
    Relation.EqvGen (ntMove (m + 7)) σ (ntEven (m + 7)) ∨
      Relation.EqvGen (ntMove (m + 7)) σ (ntOdd (m + 5)) := by
  induction m with
  | zero => exact ntSmall7 hσ
  | succ m IH =>
    have hE := hσ.1
    obtain ⟨y, ρ, hρ, heq⟩ := ntDeletion (k := m + 6) (by omega) hσ
    have hyv : (y ≠ 0 ∨ σ y ≠ Fin.last (m + 5 + 2)) ∧
        (y ≠ Fin.last (m + 5 + 2) ∨ σ y ≠ 0) := by
      constructor
      · by_cases hy : y = 0
        · refine Or.inr ?_
          intro hcon
          rw [hy] at hcon
          exact hE.1 hcon
        · exact Or.inl hy
      · by_cases hy : y = Fin.last (m + 5 + 2)
        · refine Or.inr ?_
          intro hcon
          rw [hy] at hcon
          exact hE.2 hcon
        · exact Or.inl hy
    have hIH : ∀ ρ ∈ ntG (m + 5 + 1),
        Relation.EqvGen (ntMove (m + 5 + 2)) ρ (ntEven (m + 5 + 2)) ∨
          Relation.EqvGen (ntMove (m + 5 + 2)) ρ (ntOdd (m + 5)) :=
      fun ρ hρ => IH hρ
    have hm55 : 5 ≤ m + 5 := by omega
    rw [heq]
    exact ntInsertion (m := m + 5) hm55 hIH hρ hyv

/-- The extreme-avoiding count is `n + 1`. -/
private lemma ntE_formula (m : ℕ) :
    ntncl (ntMove (m + 7)) (ntE (m + 6)) = m + 8 := by
  have hjpf : ∀ t : Fin (m + 6), t.val + 1 + 1 ≤ m + 7 := by
    intro t
    have ht := t.is_lt
    omega
  have hex : ∀ t : Fin (m + 6), ∃ hub ∈ ntK (m + 7) (t.val + 1) (hjpf t),
      ∀ κ ∈ ntK (m + 7) (t.val + 1) (hjpf t),
        Relation.EqvGen (ntMove (m + 7)) κ hub := by
    intro t
    have ht := t.is_lt
    exact ntK_hub (by omega) (by omega) (hjpf t)
  choose hub hhubmem hhubreach using hex
  have hsub : ∀ t : Fin (m + 6),
      ntK (m + 7) (t.val + 1) (hjpf t) ⊆ ntE (m + 6) := by
    intro t
    have ht := t.is_lt
    exact ntK_sub_E (by omega) (hjpf t)
  have hirr : ∀ a b : Equiv.Perm (Fin (m + 7)),
      ntMove (m + 7) a b → a ≠ b :=
    fun a b h => ntMove_ne h
  have hevenK : ∀ t : Fin (m + 6),
      ntEven (m + 7) ∉ ntK (m + 7) (t.val + 1) (hjpf t) := by
    intro t
    exact ntInc5_notK (k := m + 5) (hjpf t) (ntEven_mem m).2.2
  have hoddK : ∀ t : Fin (m + 6),
      ntOdd (m + 5) ∉ ntK (m + 7) (t.val + 1) (hjpf t) := by
    intro t
    exact ntInc5_notK (k := m + 5) (hjpf t) (ntOdd_mem m).2.2
  have hclosed : ∀ t : Fin (m + 6),
      ∀ x ∈ ntK (m + 7) (t.val + 1) (hjpf t), ∀ y : Equiv.Perm (Fin (m + 7)),
        (ntMove (m + 7) x y ∨ ntMove (m + 7) y x) →
          y ∈ ntK (m + 7) (t.val + 1) (hjpf t) := by
    intro t x hx y h
    exact ntK_closed (hjpf t) hx h
  refine ntNcl_eq_of_reps (x := fun k : Fin (m + 8) =>
    if h : k.val < m + 6 then hub ⟨k.val, h⟩
    else if _ : k.val = m + 6 then ntEven (m + 7) else ntOdd (m + 5)) ?_ ?_ ?_ ?_
  · intro k
    by_cases hk : k.val < m + 6
    · simp only [dite_eq_left hk]
      exact hsub ⟨k.val, hk⟩ (hhubmem _)
    · by_cases hk6 : k.val = m + 6
      · simp only [dite_eq_right hk, dite_eq_left hk6]
        exact (ntEven_mem m).1
      · simp only [dite_eq_right hk, dite_eq_right hk6]
        exact (ntOdd_mem m).1
  · intro k
    by_cases hk : k.val < m + 6
    · simp only [dite_eq_left hk]
      exact (ntNcl_nontrivial_iff hirr).mpr (ntPat_move (hhubmem _).2)
    · by_cases hk6 : k.val = m + 6
      · simp only [dite_eq_right hk, dite_eq_left hk6]
        exact (ntNcl_nontrivial_iff hirr).mpr (ntPat_move (ntEven_mem m).2.1)
      · simp only [dite_eq_right hk, dite_eq_right hk6]
        exact (ntNcl_nontrivial_iff hirr).mpr (ntPat_move (ntOdd_mem m).2.1)
  · intro k l hkl h
    have hsign_even : Equiv.Perm.sign (ntEven (m + 7)) = 1 := by
      unfold ntEven
      exact Equiv.Perm.sign_one
    have hsign_odd : Equiv.Perm.sign (ntOdd (m + 5)) = -1 := by
      unfold ntOdd
      apply Equiv.Perm.sign_swap
      intro hcon
      have e2 : m + 5 = m + 5 + 1 := congrArg Fin.val hcon
      omega
    by_cases hk : k.val < m + 6 <;> by_cases hl : l.val < m + 6
    · simp only [dite_eq_left hk, dite_eq_left hl] at h
      set t1 : Fin (m + 6) := ⟨k.val, hk⟩
      set t2 : Fin (m + 6) := ⟨l.val, hl⟩
      have hv1 : t1.val = k.val := rfl
      have hv2 : t2.val = l.val := rfl
      have ht12 : t1 ≠ t2 := by
        intro e
        apply hkl
        have e3 := congrArg Fin.val e
        exact Fin.ext (hv1.symm.trans (e3.trans hv2))
      have hj12 : t1.val + 1 ≠ t2.val + 1 := by
        intro e
        apply ht12
        apply Fin.ext
        omega
      have hdisj := ntK_disjoint (n := m + 7) (j := t1.val + 1) (k := t2.val + 1)
        (by omega) (by have h1 := t1.is_lt; omega) (hjpf t1)
        (by have h2 := t2.is_lt; omega) (hjpf t2) hj12
      have hmem1 : hub t2 ∈ ntK (m + 7) (t1.val + 1) (hjpf t1) :=
        (ntClosed_mem (hclosed t1) h).mp (hhubmem t1)
      exact Set.disjoint_left.mp hdisj hmem1 (hhubmem t2)
    · by_cases hl6 : l.val = m + 6
      · simp only [dite_eq_left hk, dite_eq_right hl, dite_eq_left hl6] at h
        set t1 : Fin (m + 6) := ⟨k.val, hk⟩
        have hmemE : ntEven (m + 7) ∈ ntK (m + 7) (t1.val + 1) (hjpf t1) :=
          (ntClosed_mem (hclosed t1) h).mp (hhubmem t1)
        exact hevenK t1 hmemE
      · simp only [dite_eq_left hk, dite_eq_right hl, dite_eq_right hl6] at h
        set t1 : Fin (m + 6) := ⟨k.val, hk⟩
        have hmemO : ntOdd (m + 5) ∈ ntK (m + 7) (t1.val + 1) (hjpf t1) :=
          (ntClosed_mem (hclosed t1) h).mp (hhubmem t1)
        exact hoddK t1 hmemO
    · by_cases hk6 : k.val = m + 6
      · simp only [dite_eq_right hk, dite_eq_left hk6, dite_eq_left hl] at h
        set t2 : Fin (m + 6) := ⟨l.val, hl⟩
        have h' : Relation.EqvGen (ntMove (m + 7)) (hub t2) (ntEven (m + 7)) :=
          Relation.EqvGen.symm _ _ h
        have hmemE : ntEven (m + 7) ∈ ntK (m + 7) (t2.val + 1) (hjpf t2) :=
          (ntClosed_mem (hclosed t2) h').mp (hhubmem t2)
        exact hevenK t2 hmemE
      · simp only [dite_eq_right hk, dite_eq_right hk6, dite_eq_left hl] at h
        set t2 : Fin (m + 6) := ⟨l.val, hl⟩
        have h' : Relation.EqvGen (ntMove (m + 7)) (hub t2) (ntOdd (m + 5)) :=
          Relation.EqvGen.symm _ _ h
        have hmemO : ntOdd (m + 5) ∈ ntK (m + 7) (t2.val + 1) (hjpf t2) :=
          (ntClosed_mem (hclosed t2) h').mp (hhubmem t2)
        exact hoddK t2 hmemO
    · by_cases hk6 : k.val = m + 6 <;> by_cases hl6 : l.val = m + 6
      · apply hkl
        apply Fin.ext
        omega
      · simp only [dite_eq_right hk, dite_eq_left hk6, dite_eq_right hl,
          dite_eq_right hl6] at h
        have hs := ntEqvGen_sign h
        rw [hsign_even, hsign_odd] at hs
        exact absurd hs (by decide)
      · simp only [dite_eq_right hk, dite_eq_right hk6, dite_eq_right hl,
          dite_eq_left hl6] at h
        have hs := ntEqvGen_sign h
        rw [hsign_odd, hsign_even] at hs
        exact absurd hs (by decide)
      · apply hkl
        apply Fin.ext
        have hkk := k.is_lt
        have hll := l.is_lt
        omega
  · intro z hzE hcardz
    obtain ⟨y, hy⟩ := (ntNcl_nontrivial_iff hirr).mp hcardz
    have hpat : ntPat (m + 7) z := ntMove_pat hy
    by_cases hex : ∃ t : Fin (m + 6), z ∈ ntK (m + 7) (t.val + 1) (hjpf t)
    · obtain ⟨t, hmem⟩ := hex
      have htk : t.val < m + 8 := by
        have ht := t.is_lt
        omega
      refine ⟨⟨t.val, htk⟩, ?_⟩
      have hlt : (⟨t.val, htk⟩ : Fin (m + 8)).val < m + 6 := t.is_lt
      simp only [dite_eq_left hlt]
      have hteq : (⟨(⟨t.val, htk⟩ : Fin (m + 8)).val, hlt⟩ : Fin (m + 6)) = t :=
        Fin.ext rfl
      rw [hteq]
      exact hhubreach t z hmem
    · have hzG : z ∈ ntG (m + 6) := by
        refine ⟨hzE, hpat, ?_⟩
        intro j hj hmem
        by_cases hj0 : j = 0
        · subst hj0
          rw [ntK_zero_empty hj] at hmem
          exact absurd hmem (Set.notMem_empty z)
        · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
          have hjm : j' < m + 6 := by omega
          refine hex ⟨⟨j', hjm⟩, ?_⟩
          exact hmem
      rcases ntG_two m hzG with h | h
      · have htk : m + 6 < m + 8 := by omega
        refine ⟨⟨m + 6, htk⟩, ?_⟩
        have hval : ((⟨m + 6, htk⟩ : Fin (m + 8)).val) = m + 6 := rfl
        have hnlt : ¬ ((⟨m + 6, htk⟩ : Fin (m + 8)).val < m + 6) := by omega
        simp only [dite_eq_right hnlt]
        exact h
      · have htk : m + 7 < m + 8 := by omega
        refine ⟨⟨m + 7, htk⟩, ?_⟩
        have hval : ((⟨m + 7, htk⟩ : Fin (m + 8)).val) = m + 7 := rfl
        have hnlt : ¬ ((⟨m + 7, htk⟩ : Fin (m + 8)).val < m + 6) := by omega
        have hne6 : ¬ ((⟨m + 7, htk⟩ : Fin (m + 8)).val = m + 6) := by omega
        simp only [dite_eq_right hnlt, dite_eq_right hne6]
        exact h

/-- The truncated subtraction in the formula never truncates for `n ≥ 5`. -/
private lemma ntNoTrunc (n : ℕ) (hn : 5 ≤ n) : 55 * n ≤ n ^ 3 + 6 * n ^ 2 := by
  have h2 : 25 ≤ n ^ 2 := by
    have h := Nat.mul_le_mul hn hn
    simpa [pow_two] using h
  have h6 : 30 ≤ 6 * n := by omega
  have h55 : 55 ≤ n ^ 2 + 6 * n := by omega
  have hmul := Nat.mul_le_mul (le_refl n) h55
  rw [mul_comm 55 n, show n ^ 3 + 6 * n ^ 2 = n * (n ^ 2 + 6 * n) from by ring]
  exact hmul

/-- The formula numerator casts to integers without truncation issues. -/
private lemma ntNum_cast (k : ℕ) (hk : 5 ≤ k) :
    (((k ^ 3 + 6 * k ^ 2 - 55 * k + 54 : ℕ)) : ℤ) =
      (k : ℤ) ^ 3 + 6 * (k : ℤ) ^ 2 - 55 * (k : ℤ) + 54 := by
  have hle := ntNoTrunc k hk
  rw [Nat.cast_add, Nat.cast_sub hle]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- The multiplied-out step identity for the formula numerator, over `ℤ`. -/
private lemma ntPoly_step (n : ℕ) :
    2 * ((((n + 6 : ℕ)) : ℤ) ^ 3 + 6 * (((n + 6 : ℕ)) : ℤ) ^ 2 -
        55 * (((n + 6 : ℕ)) : ℤ) + 54) -
      ((((n + 5 : ℕ)) : ℤ) ^ 3 + 6 * (((n + 5 : ℕ)) : ℤ) ^ 2 -
        55 * (((n + 5 : ℕ)) : ℤ) + 54) +
      6 * ((((n : ℕ)) : ℤ) + 8) =
      ((((n + 7 : ℕ)) : ℤ) ^ 3 + 6 * (((n + 7 : ℕ)) : ℤ) ^ 2 -
        55 * (((n + 7 : ℕ)) : ℤ) + 54) := by
  push_cast
  ring

/-- The class count equals the formula for all `n ≥ 5`. -/
private lemma ntCount_eq (k : ℕ) (hk : 5 ≤ k) :
    ntncl (ntMove k) Set.univ = (k ^ 3 + 6 * k ^ 2 - 55 * k + 54) / 6 := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 5 := ⟨k - 5, by omega⟩
  have htwo : ∀ t, 6 * ntncl (ntMove (t + 5)) Set.univ =
      (t + 5) ^ 3 + 6 * (t + 5) ^ 2 - 55 * (t + 5) + 54 := by
    intro t
    induction t using Nat.twoStepInduction with
    | zero =>
      have h : 6 * ntncl (ntMove 5) Set.univ =
          5 ^ 3 + 6 * 5 ^ 2 - 55 * 5 + 54 := by
        norm_num [ntSmall5]
      exact h
    | one =>
      have h : 6 * ntncl (ntMove 6) Set.univ =
          6 ^ 3 + 6 * 6 ^ 2 - 55 * 6 + 54 := by
        norm_num [ntSmall6]
      exact h
    | more n ih1 ih2 =>
      have hrec := ntCount_recursion (n + 5)
      have he' : ntncl (ntMove (n + 5 + 2)) (ntE (n + 5 + 1)) = n + 8 :=
        ntE_formula n
      rw [he'] at hrec
      have hrec' : ntncl (ntMove (n + 7)) Set.univ +
          ntncl (ntMove (n + 5)) Set.univ =
          2 * ntncl (ntMove (n + 6)) Set.univ + (n + 8) := hrec
      have hgoal : 6 * ntncl (ntMove (n + 7)) Set.univ =
          (n + 7) ^ 3 + 6 * (n + 7) ^ 2 - 55 * (n + 7) + 54 := by
        have ih1Z : (6 : ℤ) * ((ntncl (ntMove (n + 5)) Set.univ : ℕ) : ℤ) =
            ((((n + 5) ^ 3 + 6 * (n + 5) ^ 2 - 55 * (n + 5) + 54 : ℕ)) : ℤ) := by
          exact_mod_cast ih1
        have ih2Z : (6 : ℤ) * ((ntncl (ntMove (n + 6)) Set.univ : ℕ) : ℤ) =
            ((((n + 6) ^ 3 + 6 * (n + 6) ^ 2 - 55 * (n + 6) + 54 : ℕ)) : ℤ) := by
          exact_mod_cast ih2
        have hrecZ : (6 : ℤ) * ((ntncl (ntMove (n + 7)) Set.univ : ℕ) : ℤ) =
            2 * (6 * ((ntncl (ntMove (n + 6)) Set.univ : ℕ) : ℤ)) -
              6 * ((ntncl (ntMove (n + 5)) Set.univ : ℕ) : ℤ) +
              6 * ((((n : ℕ) + 8 : ℕ)) : ℤ) := by
          have hZ : ((ntncl (ntMove (n + 7)) Set.univ : ℕ) : ℤ) +
              ((ntncl (ntMove (n + 5)) Set.univ : ℕ) : ℤ) =
              2 * ((ntncl (ntMove (n + 6)) Set.univ : ℕ) : ℤ) +
              ((((n : ℕ) + 8 : ℕ)) : ℤ) := by
            exact_mod_cast hrec'
          linarith
        rw [ih1Z, ih2Z] at hrecZ
        have hcast8 : ((((n : ℕ) + 8 : ℕ)) : ℤ) = ((n : ℕ) : ℤ) + 8 := by
          push_cast
          ring
        rw [hcast8] at hrecZ
        have h5 := ntNum_cast (n + 5) (by omega)
        have h6 := ntNum_cast (n + 6) (by omega)
        have h7 := ntNum_cast (n + 7) (by omega)
        rw [h5, h6] at hrecZ
        have hfin : (6 : ℤ) * ((ntncl (ntMove (n + 7)) Set.univ : ℕ) : ℤ) =
            ((((n + 7) ^ 3 + 6 * (n + 7) ^ 2 - 55 * (n + 7) + 54 : ℕ)) : ℤ) := by
          rw [hrecZ, h7]
          exact ntPoly_step n
        exact_mod_cast hfin
      exact hgoal
  have hP := htwo t
  omega

end MetaMathlibExt

@[expose] public section

namespace MetaMathlibExt

/-- **Nontrivial classes under {1234, 3412}-pattern replacement.** Let $n \ge 7$ and let $S_n$ be
the group of permutations of $\{0, 1, \dots, n - 1\}$. A move takes $\sigma \in S_n$ with positions
$i_1 < i_2 < i_3 < i_4$ such that $\sigma(i_1) < \sigma(i_2) < \sigma(i_3) < \sigma(i_4)$ to the
permutation $\tau$ with $\tau(i_1) = \sigma(i_3)$, $\tau(i_2) = \sigma(i_4)$,
$\tau(i_3) = \sigma(i_1)$, $\tau(i_4) = \sigma(i_2)$ and $\tau(j) = \sigma(j)$ for every other
position $j$; that is, it replaces an occurrence of the pattern $1234$ by one of $3412$. Call two
permutations equivalent when one is reached from the other by a finite sequence of moves and
reverse moves. Then the number of equivalence classes with more than one element is
$(n^3 + 6n^2 - 55n + 54)/6$.

This formula was conjectured by Ma; its values form sequence A330395 in the OEIS. The proof
decomposes the exceptional set into swap classes and a generic part. Kernel-checked finite
certificates handle the $S_5$ and $S_6$ classes, reachability in $S_7$ and the deletion boundary
in $S_8$. Point insertion then gives a recurrence, whose solution is the displayed polynomial.

Proves `Wanted` entry `card_nontrivial_1234_3412_classes`.

Source: Quinn Perian, Bella Xu, and Alexander Lu Zhang, "Counting the Nontrivial Equivalence Classes
of Sn Under {1234,3412}-Pattern-Replacement", Journal of Integer Sequences 23 (2020), Article
20.10.2, Theorem `thm:nontrivial`, lines 172-175,
<https://cs.uwaterloo.ca/journals/JIS/VOL23/Zhang/zhang6.tex>.
-/
public theorem card_nontrivial_1234_3412_classes :
    ∀ (n : ℕ), 7 ≤ n →
      let OneMove : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop :=
        fun σ τ => ∃ i1 i2 i3 i4 : Fin n,
          i1.val < i2.val ∧ i2.val < i3.val ∧ i3.val < i4.val ∧
            σ i1 < σ i2 ∧ σ i2 < σ i3 ∧ σ i3 < σ i4 ∧
            τ i1 = σ i3 ∧ τ i2 = σ i4 ∧ τ i3 = σ i1 ∧ τ i4 = σ i2 ∧
            ∀ j : Fin n, j ≠ i1 → j ≠ i2 → j ≠ i3 → j ≠ i4 → τ j = σ j;
      Nat.card { C : Set (Equiv.Perm (Fin n)) //
          ∃ σ, C = { τ | Relation.EqvGen OneMove σ τ } ∧ 1 < Nat.card ↥C } =
        (n ^ 3 + 6 * n ^ 2 - 55 * n + 54) / 6 := by
  intro n hn
  have hequiv : Nat.card { C : Set (Equiv.Perm (Fin n)) //
        ∃ σ, C = { τ | Relation.EqvGen (ntMove n) σ τ } ∧ 1 < Nat.card ↥C } =
      ntncl (ntMove n) Set.univ :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun C => by
      constructor
      · rintro ⟨σ, hC, hcard⟩
        exact ⟨σ, Set.mem_univ σ, hC, hcard⟩
      · rintro ⟨σ, -, hC, hcard⟩
        exact ⟨σ, hC, hcard⟩))
  have hfin : ntncl (ntMove n) Set.univ =
      (n ^ 3 + 6 * n ^ 2 - 55 * n + 54) / 6 :=
    ntCount_eq n (by omega)
  exact hequiv.trans hfin

end MetaMathlibExt
