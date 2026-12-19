/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ErasureListWeights
public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FieldSimp

/-!
# A shortening converse for generalized distance

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.16(3)–(4), pp. 156–157.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace Cslib.CodingTheory.ShortenedSubcodeSupport

open Finset Module LinearCode
open scoped LinearAlgebra.Projectivization

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

-- The shortening steps below pass between linear codes `D ≤ C`. `supp D` abbreviates the support
-- of `D` as a subcode of itself, `subcodeSupport (⊤ : Submodule F D)`.
private noncomputable abbrev supp (C : LinearCode F (Fin n)) : Finset (Fin n) :=
  subcodeSupport (⊤ : Submodule F C)

omit [Fintype F] in
private lemma mem_subcodeSupport {C : LinearCode F (Fin n)} {D : Submodule F C} {i : Fin n} :
    i ∈ subcodeSupport D ↔ ∃ x ∈ D, x.val i ≠ 0 := by
  classical simp [LinearCode.subcodeSupport]

omit [Fintype F] in
private lemma mem_supp {C : LinearCode F (Fin n)} {i : Fin n} :
    i ∈ supp C ↔ ∃ x ∈ C, x i ≠ 0 := by
  rw [supp, mem_subcodeSupport]
  exact ⟨fun ⟨x, _, hx⟩ ↦ ⟨x.val, x.prop, hx⟩, fun ⟨x, hC, hx⟩ ↦ ⟨⟨x, hC⟩, trivial, hx⟩⟩

omit [Fintype F] in
private lemma supp_mono {C D : LinearCode F (Fin n)} (h : D ≤ C) : supp D ⊆ supp C := by
  intro i hi
  obtain ⟨x, hx, hn⟩ := mem_supp.mp hi
  exact mem_supp.mpr ⟨x, h hx, hn⟩

private lemma one_cut (C : LinearCode F (Fin n)) {j : ℕ} (hj : finrank F C = j + 1) :
    let q := Fintype.card F
    ∃ D ≤ C, finrank F D = j ∧ (supp D).card < (supp C).card ∧
      (supp D).card * (q ^ (j + 1) - 1) ≤ (supp C).card * (q * (q ^ j - 1)) := by
  classical
  let q := Fintype.card F
  let X := supp C
  let f (i : Fin n) : Dual F C := (LinearMap.proj i).comp C.subtype
  have hn i (hi : i ∈ X) : f i ≠ 0 := by
    obtain ⟨x, hx, hne⟩ := mem_supp.mp hi
    exact fun he ↦ hne (LinearMap.congr_fun he ⟨x, hx⟩)
  have hX : X.Nonempty := by
    obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show C ≠ ⊥ by rintro rfl; simp at hj)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, mem_supp.mpr ⟨x, hx, hi⟩⟩
  let p (i : Fin n) := if h : i ∈ X then Projectivization.mk F (f i) (hn i h)
    else Projectivization.mk F (f hX.choose) (hn _ hX.choose_spec)
  let fiber i := X.filter fun z ↦ p z = p i
  obtain ⟨i, hi, hm⟩ := exists_max_image X (fun i ↦ (fiber i).card) hX
  let D := (f i).ker.map C.subtype
  have hDC : D ≤ C := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.prop
  have hdim : finrank F D = j := by
    have he := (Submodule.equivMapOfInjective _ C.subtype_injective (f i).ker).finrank_eq
    have := Dual.finrank_ker_add_one_of_ne_zero (hn i hi)
    change finrank F (f i).ker = finrank F D at he
    omega
  have hdis : supp D ⊆ X \ fiber i := by
    intro z hz
    have hzX : z ∈ X := supp_mono hDC hz
    refine mem_sdiff.mpr ⟨hzX, fun hz' ↦ ?_⟩
    have he : p z = p i := (mem_filter.mp hz').2
    simp only [p, dite_eq_left hzX, dite_eq_left hi] at he
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp he
    obtain ⟨_, ⟨x, hx, rfl⟩, hne⟩ := mem_supp.mp hz
    apply hne
    change f z x = 0
    rw [← hc, LinearMap.smul_apply, show f i x = 0 from hx, smul_zero]
  have hl : (supp D).card + (fiber i).card ≤ X.card :=
    (Nat.add_le_add_right (card_le_card hdis) _).trans_eq
      (card_sdiff_add_card_eq_card (filter_subset ..))
  have hpos : 0 < (fiber i).card := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩
  refine ⟨D, hDC, hdim, (show (supp D).card < X.card by omega), ?_⟩
  let P := ℙ F (Dual F C)
  let : _root_.Finite (Dual F C) := Finite.of_injective (fun g : Dual F C ↦ (g : C → F))
    DFunLike.coe_injective
  let : Fintype P := Fintype.ofFinite _
  have hc : Fintype.card P * (q - 1) = q ^ (j + 1) - 1 := by
    rw [← Nat.card_eq_fintype_card]
    simpa [q, Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, hj] using
      (Projectivization.card F (Dual F C)).symm
  have hg : X.card ≤ Fintype.card P * (fiber i).card := calc
    _ = _ := card_eq_sum_card_image p X
    _ ≤ ∑ _z ∈ X.image p, (fiber i).card := by
      apply sum_le_sum; rintro _ hz
      obtain ⟨z, hz', rfl⟩ := mem_image.mp hz
      exact hm z hz'
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (fiber i).card (card_le_univ (X.image p))
  have hq : 0 < q := Fintype.card_pos
  have ident : q * (q ^ j - 1) + (q - 1) = q ^ (j + 1) - 1 := by
    rw [Nat.mul_sub, Nat.mul_one, pow_succ']
    have hle : q ≤ q * q ^ j := Nat.le_mul_of_pos_right _ (Nat.pow_pos hq)
    omega
  have hmain := Nat.mul_le_mul_right (q ^ (j + 1) - 1) hl
  have hpart : X.card * (q - 1) ≤ (fiber i).card * (q ^ (j + 1) - 1) := by
    rw [← hc]; simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.mul_le_mul_right (q - 1) hg
  rw [Nat.add_mul] at hmain
  have hab := congrArg (X.card * ·) ident
  rw [Nat.mul_add] at hab
  change (supp D).card * (q ^ (j + 1) - 1) ≤ X.card * (q * (q ^ j - 1))
  omega

omit [Fintype F] in
private lemma shorten [Finite F] {s j : ℕ} (C : LinearCode F (Fin n))
    (hC : finrank F C = s + j) :
    ∃ B ≤ C, finrank F B = s ∧ (supp B).card + j ≤ (supp C).card := by
  have := Fintype.ofFinite F
  induction j generalizing C with
  | zero => exact ⟨C, le_rfl, by simpa using hC, by simp⟩
  | succ j ih =>
    obtain ⟨D, hDC, hdim, hl, _⟩ := one_cut C (j := s + j) (by omega)
    obtain ⟨B, hBD, hd, hb⟩ := ih D hdim
    exact ⟨B, hBD.trans hDC, hd, by omega⟩

private lemma descend {r j : ℕ} (hr : 0 < r) (C : LinearCode F (Fin n)) (hC : finrank F C = r + j) :
    let q := Fintype.card F
    ∃ D ≤ C, finrank F D = r ∧
      (supp D).card * (q ^ (r + j) - 1) ≤ (supp C).card * q ^ j * (q ^ r - 1) := by
  let q := Fintype.card F
  induction j generalizing C with
  | zero => exact ⟨C, le_rfl, by simpa using hC, by simp⟩
  | succ j ih =>
    obtain ⟨E, hEC, hd, he⟩ := one_cut C (j := r + j) (by omega)
    obtain ⟨D, hDE, hdim, hD⟩ := ih E hd
    let z := q ^ (r + j) - 1
    let z' := q ^ (r + j + 1) - 1
    have hz : 0 < z := Nat.sub_pos_of_lt (one_lt_pow₀ Fintype.one_lt_card (by omega))
    refine ⟨D, hDE.trans hEC, hdim, Nat.le_of_mul_le_mul_right ?_ hz⟩
    change (supp D).card * z' * z ≤ (supp C).card * q ^ (j + 1) * (q ^ r - 1) * z
    calc
      _ = (supp D).card * z * z' := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ hD
      _ = (supp E).card * z' * (q ^ j * (q ^ r - 1)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ he.2
      _ = _ := by rw [pow_succ]; dsimp only [z, q]; ac_rfl

private lemma exists_small_code {r s : ℕ} (C : LinearCode F (Fin n)) (hr : 0 < r) (hrs : r ≤ s)
    (hsk : s ≤ finrank F C) : let q := Fintype.card F
    ∃ D ≤ C, finrank F D = r ∧ (supp D).card * (q ^ s - 1) ≤
      (n - finrank F C + s) * q ^ (s - r) * (q ^ r - 1) := by
  have hk : finrank F C ≤ n := by simpa using C.finrank_le
  obtain ⟨B, hBC, hd, hB⟩ := shorten (s := s) (j := finrank F C - s) C (by omega)
  obtain ⟨D, hDB, hrank, hD⟩ := descend (j := s - r) hr B (by omega)
  rw [Nat.add_sub_of_le hrs] at hD
  have hN : (supp C).card ≤ n := (supp C).card_le_univ.trans_eq (Fintype.card_fin n)
  exact ⟨D, hDB.trans hBC, hrank, hD.trans (by gcongr; omega)⟩

-- A linear code `D ≤ C`, seen as a subcode of `C`, keeps its dimension and its support.
omit [Fintype F] in
private lemma comap_finrank {C D : LinearCode F (Fin n)} (h : D ≤ C) :
    finrank F (D.comap C.subtype) = finrank F D := by
  rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_eq_right.mpr h]

omit [Fintype F] in
private lemma comap_support {C D : LinearCode F (Fin n)} (h : D ≤ C) :
    subcodeSupport (D.comap C.subtype) = supp D := by
  ext i
  rw [mem_subcodeSupport, mem_supp]
  exact ⟨fun ⟨x, hx, hn⟩ ↦ ⟨x.val, hx, hn⟩, fun ⟨x, hx, hn⟩ ↦ ⟨⟨x, h hx⟩, hx, hn⟩⟩

/-- **Shortening bound for a generalized distance.**
Let $C$ have length $n$ and dimension $k$ over a field of order $q$, with $1\le r\le s\le k$.
There is an $r$-dimensional subcode $D$ of $C$ whose support (`subcodeSupport D`, the
coordinates where some word of $D$ is nonzero) has at most $(n-k+s)(1-q^{-r})/(1-q^{-s})$
elements. The statement is in integer form: $|\mathrm{supp}\,D|\,(q^s-1)\le
(n-k+s)\,q^{s-r}(q^r-1)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.16(3), p. 156. It asks for an asymptotic
generalized-distance converse and suggests using a related code. The finite support bound after
shortening to an intermediate dimension s is proved here.
-/
theorem exists_small {r s : ℕ} (C : LinearCode F (Fin n)) (hr : 0 < r) (hrs : r ≤ s)
    (hsk : s ≤ finrank F C) : let q := Fintype.card F
    ∃ D : Submodule F C, finrank F D = r ∧ (subcodeSupport D).card * (q ^ s - 1) ≤
      (n - finrank F C + s) * q ^ (s - r) * (q ^ r - 1) := by
  obtain ⟨D, hDC, hd, h⟩ := exists_small_code C hr hrs hsk
  exact ⟨D.comap C.subtype, (comap_finrank hDC).trans hd, (comap_support hDC).symm ▸ h⟩

private lemma log_cut {r s : ℕ} (C : LinearCode F (Fin n)) (hr : 0 < r) (hrs : r ≤ s)
    (hsk : s ≤ finrank F C) (hn : n ≤ Fintype.card F ^ s) : let u := Fintype.card F ^ r
    ∃ D ≤ C, finrank F D = r ∧ (supp D).card * u ≤ (n - finrank F C + s) * (u - 1) + u := by
  intro u
  let q := Fintype.card F
  let v := q ^ (s - r)
  let N := n - finrank F C + s
  have hq : 0 < q := Fintype.card_pos
  have hv : 0 < v := Nat.pow_pos hq
  have hp : v * u = q ^ s := by dsimp [v, u, q]; rw [← pow_add, Nat.sub_add_cancel hrs]
  obtain ⟨D, hDC, hd, h⟩ := exists_small_code C hr hrs hsk
  have ha := (supp D).card_le_univ.trans_eq (Fintype.card_fin n)
  have H := Nat.add_le_add h (ha.trans hn)
  have hs : q ^ s - 1 + 1 = q ^ s := Nat.sub_add_cancel (Nat.pow_pos hq)
  refine ⟨D, hDC, hd, Nat.le_of_mul_le_mul_left ?_ hv⟩
  calc
    _ = (supp D).card * q ^ s := by rw [← hp]; ac_rfl
    _ = (supp D).card * (q ^ s - 1) + (supp D).card := by
      conv_lhs => rw [← hs, Nat.mul_add, Nat.mul_one]
    _ ≤ _ := H
    _ = _ := by change N * v * (u - 1) + q ^ s = v * (N * (u - 1) + u); rw [← hp]; ring

/-- **Dimension-rate converse with logarithmic overhead.**
For a positive-length linear code of dimension $k$ over $F_q$, fix $r\ge1$ and take
$s=\max(r,\lceil\log_q n\rceil)\le k$. Suppose $d\le d_r(C)$, the $r$th generalized Hamming
weight of $C$ (`generalizedHammingWeight C r`). Then $k/n$ is at most
$1-(d/n)q^r/(q^r-1)+(s+2)/n$. For fixed $q,r$ the displayed overhead tends to zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.16(3), p. 156. The requested rate bound has o(1)
slack. Here the explicit (s+2)/n overhead is derived for s=max(r,⌈log_q n⌉)≤k. -/
theorem rate_bound (C : LinearCode F (Fin n)) {r d : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hsk : max r (Nat.clog (Fintype.card F) n) ≤ finrank F C)
    (hd : (d : ℕ∞) ≤ generalizedHammingWeight C r) :
    let u : ℝ := Fintype.card F ^ r
    let s := max r (Nat.clog (Fintype.card F) n)
    (finrank F C : ℝ) / n ≤ 1 - (d / n : ℝ) * u / (u - 1) + ((s : ℝ) + 2) / n := by
  intro u s
  have hs : n ≤ Fintype.card F ^ s :=
    (Nat.clog_le_iff_le_pow Fintype.one_lt_card).mp (le_max_right ..)
  obtain ⟨D, hDC, hdD, h⟩ := log_cut C hr (le_max_left ..) hsk hs
  let v := Fintype.card F ^ r
  have hdD' : d ≤ (supp D).card := by
    have hw : generalizedHammingWeight C r ≤ ((supp D).card : ℕ∞) := by
      rw [← comap_support hDC]
      exact iInf₂_le (f := fun (D : Submodule F C) (_ : finrank F D = r) ↦
        ((subcodeSupport D).card : ℕ∞)) _ ((comap_finrank hDC).trans hdD)
    exact_mod_cast hd.trans hw
  have hh := (Nat.mul_le_mul_right v hdD').trans h
  have hv : 2 ≤ v := one_lt_pow₀ Fintype.one_lt_card hr.ne'
  have hk : finrank F C ≤ n := by simpa using C.finrank_le
  have hvu : (v : ℝ) = u := by simp [v, u]
  have hu : (2 : ℝ) ≤ u := hvu ▸ (show (2 : ℝ) ≤ v by exact_mod_cast hv)
  have H : (d : ℝ) * u ≤ (n - (finrank F C : ℝ) + s) * (u - 1) + u := by
    have he := Nat.cast_le (α := ℝ).mpr hh
    change ((d * v : ℕ) : ℝ) ≤ (((n - finrank F C + s) * (v - 1) + v : ℕ) : ℝ) at he
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hk, Nat.cast_sub (by omega : 1 ≤ v),
      Nat.cast_one, hvu] using he
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hu' : 0 < u - 1 := by linarith
  field_simp
  nlinarith only [H, hu]

/-- **Finite erasure list obstruction for positive-rate codes.**
Let $q\le m\le n$ with $q$ the field size and let $k\ge\lceil\log_q n\rceil+2$. Suppose that
after erasing any $E$ of size at most $n(1-1/m)$ there are at most $L$ codewords agreeing with
zero on all unerased coordinates. Then $L\ge q^{\lfloor\log_q m\rfloor}$ and $m<qL$. In particular
any list bound valid for all messages must be of order at least $1/\varepsilon$ for fixed $q$
and $\varepsilon=1/m$. Positive-rate
families satisfy the logarithmic dimension hypothesis at sufficiently large lengths.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.16(4), p. 157. It asks for Ω(1/ε) list size at
positive rate. Here ε=1/m and k≥⌈log_q n⌉+2 yield the finite bounds L≥q^⌊log_q m⌋ and m<qL. -/
theorem erasure_list (C : LinearCode F (Fin n)) {m L : ℕ} (hm : Fintype.card F ≤ m) (hmn : m ≤ n)
    (hk : Nat.clog (Fintype.card F) n + 2 ≤ finrank F C)
    (cap : ∀ E : Finset (Fin n), E.card * m ≤ n * (m - 1) →
      Nat.card {x : C // ∀ i ∉ E, x.val i = 0} ≤ L) :
    Fintype.card F ^ Nat.log (Fintype.card F) m ≤ L ∧ m < Fintype.card F * L := by
  classical
  let q := Fintype.card F
  let r := Nat.log q m
  let s := Nat.clog q n
  let u := q ^ r
  have hq : 1 < q := Fintype.one_lt_card
  have hr : 0 < r := Nat.log_pos hq hm
  have hrs : r ≤ s := (Nat.log_mono_right hmn).trans (Nat.log_le_clog ..)
  have hsk : s + 2 ≤ finrank F C := hk
  obtain ⟨D, hDC, hd, h⟩ := log_cut C hr hrs (by omega) (Nat.le_pow_clog hq n)
  have hu : 2 ≤ u := one_lt_pow₀ hq hr.ne'
  have hum : u ≤ m := Nat.pow_log_le_self q (by omega)
  have hcard : (supp D).card ≤ n := (supp D).card_le_univ.trans_eq (Fintype.card_fin n)
  have hkn : finrank F C ≤ n := by simpa using C.finrank_le
  have hh : (supp D).card * u ≤ n * (u - 1) := by
    have ha : n - finrank F C + s ≤ n - 2 := by omega
    have he := Nat.mul_le_mul_right (u - 1) ha
    change (supp D).card * u ≤ (n - finrank F C + s) * (u - 1) + u at h
    have hv := Nat.sub_add_cancel (by omega : 1 ≤ u)
    rw [Nat.sub_mul] at he
    have h2 : 2 * (u - 1) ≤ n * (u - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hE : (supp D).card * m ≤ n * (m - 1) := by
    have H := Nat.mul_le_mul_left (n - (supp D).card) hum
    rw [Nat.sub_mul, Nat.sub_mul] at H
    rw [Nat.mul_sub, Nat.mul_one] at hh ⊢
    have h₁ := Nat.mul_le_mul_right u hcard
    have h₂ := Nat.mul_le_mul_right m hcard
    have h₃ : n ≤ n * u := Nat.le_mul_of_pos_right _ (by omega)
    have h₄ : n ≤ n * m := Nat.le_mul_of_pos_right _ (by omega)
    omega
  let g (x : D) : {x : C // ∀ i ∉ supp D, x.val i = 0} :=
    ⟨⟨x.val, hDC x.prop⟩, fun i hi ↦ by_contra fun hz ↦ hi (mem_supp.mpr ⟨x.val, x.prop, hz⟩)⟩
  have H := (Nat.card_le_card_of_injective g (fun x y hxy ↦
    Subtype.ext (congrArg (fun z ↦ z.val.val) hxy))).trans (cap _ hE)
  rw [Module.natCard_eq_pow_finrank (K := F), hd, Nat.card_eq_fintype_card] at H
  refine ⟨H, (Nat.lt_pow_succ_log_self hq m).trans_le ?_⟩
  rw [pow_succ']; exact Nat.mul_le_mul_left _ H

/-- **Erasure list obstruction for erasure list-decodable codes.**
Let $q\le m\le n$ with $q$ the field size and let $k\ge\lceil\log_q n\rceil+2$. If every
erasure of at most $\lfloor n(m-1)/m\rfloor$ coordinates leaves at most $L$ codewords
consistent with each received word (`IsErasureListDecodable`), then
$L\ge q^{\lfloor\log_q m\rfloor}$ and $m<qL$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.16(4), p. 157. It asks for Ω(1/ε) list size at
positive rate. Here ε=1/m and k≥⌈log_q n⌉+2 yield the finite bounds L≥q^⌊log_q m⌋ and m<qL. -/
theorem erasure_list_of_isErasureListDecodable (C : LinearCode F (Fin n)) {m L : ℕ}
    (hm : Fintype.card F ≤ m) (hmn : m ≤ n)
    (hk : Nat.clog (Fintype.card F) n + 2 ≤ finrank F C)
    (hC : IsErasureListDecodable C (n * (m - 1) / m) L) :
    Fintype.card F ^ Nat.log (Fintype.card F) m ≤ L ∧ m < Fintype.card F * L := by
  refine erasure_list C hm hmn hk fun E hE ↦ ?_
  have hm0 : 0 < m := lt_of_lt_of_le Fintype.card_pos hm
  have h := hC E ((Nat.le_div_iff_mul_le hm0).mpr hE) 0
  simp only [Fintype.card_eq_nat_card] at h
  refine le_of_eq_of_le (Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)) h
  exact ⟨fun hx ↦ funext fun i ↦ hx i.val i.prop, fun hx i hi ↦ congrFun hx ⟨i, hi⟩⟩

end Cslib.CodingTheory.ShortenedSubcodeSupport
