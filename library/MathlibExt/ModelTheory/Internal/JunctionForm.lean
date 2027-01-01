/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.Internal.SpecializeWord
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.ModelTheory.Internal.MarkerSubstitution

/-! # Specializing reduced one-variable words at a guarded probe -/

@[expose] public section

namespace Palette.Internal
open Merz
variable {r : ℕ} {ι : Type}

/-- A marker substitution commutes with specializing covered one-variable words at `w₀`. -/
private def Commutes (u : ι → C) (b : Fin r) (j : ℕ) (X : F r) (w₀ : F r) : Prop :=
  ∀ w : Diagram.Formal r 1, Diagram.Over u w →
    Lj FreeGroup.of b j X (Diagram.specialize (fun _ => w₀) w) =
      Diagram.specialize (fun _ => Lj FreeGroup.of b j X w₀) w

/-- The guarded probe word `a^G b^(s+1) a b^(s+2) a ⋯ b^(s+K) a b^G'`. -/
private def gw (a b : Fin r) (s G G' K : ℕ) : Word r :=
  ⟨a, FreeGroup.of () ^ G⟩ :: (wg a b s K).tail ++ [⟨b, FreeGroup.of () ^ G'⟩]

private lemma wg_head (a b : Fin r) (s K : ℕ) :
    (wg a b s K).head? = some ⟨a, FreeGroup.of ()⟩ := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [wg]
    rw [List.head?_append, ih]; rfl

/-- `wg` starts with the letter `a` to the first power. -/
private lemma wg_cons {a b : Fin r} (s K : ℕ) :
    ∃ t, wg a b s K = ⟨a, FreeGroup.of ()⟩ :: t := by
  have h := wg_head a b s K
  cases e : wg a b s K with
  | nil => rw [e] at h; simp at h
  | cons p t =>
    rw [e] at h
    simp only [List.head?_cons, Option.some.injEq] at h
    exact ⟨t, by rw [h]⟩

/-- The guarded probe word is reduced. -/
private lemma gw_val {a b : Fin r} (hab : a ≠ b) (s G G' K : ℕ) (hG : G ≠ 0) (hG' : G' ≠ 0) :
    Val (gw a b s G G' K) := by
  have hv := wg_val hab s K
  obtain ⟨t, ht⟩ := wg_cons (a := a) (b := b) s K
  have hlast := wg_last a b s K
  rw [ht] at hv hlast
  have hne : ∀ x : ℕ, x ≠ 0 → (FreeGroup.of () ^ x : C) ≠ 1 := fun x hx =>
    ne_one_of_ex (by rw [ex_pow]; exact_mod_cast hx)
  simp only [gw, ht, List.tail_cons]
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with (rfl | hp) | rfl
    · exact hne G hG
    · exact hv.1 p (List.mem_cons_of_mem _ hp)
    · exact hne G' hG'
  · have htc : t.IsChain (fun p q => p.1 ≠ q.1) := hv.2.tail
    have hth : ∀ q ∈ t.head?, a ≠ q.1 := fun q hq => (List.isChain_cons.mp hv.2).1 q hq
    refine List.isChain_append.mpr ⟨List.isChain_cons.mpr ⟨hth, htc⟩,
      List.isChain_singleton _, fun x hx y hy => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    rcases t with _ | ⟨q₀, t⟩
    · simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
      subst hx; exact hab
    · have hx' : x ∈ (⟨a, FreeGroup.of ()⟩ :: q₀ :: t).getLast? := by
        rw [List.getLast?_cons_cons]; rwa [List.getLast?_cons_cons] at hx
      rw [hlast x hx']; exact hab

/-- Each fresh exponent occurs exactly once in the guarded probe word. -/
private lemma gw_once {a b : Fin r} (hab : a ≠ b) (s G G' K : ℕ) (hG : G ≠ 0) (hG' : G' ≠ 0) {j : ℕ}
    (hj : s < j) (hj' : j ≤ s + K) (hjG : G' ≠ j) : Once b j (gw a b s G G' K) := by
  refine ⟨gw_val hab s G G' K hG hG', ?_⟩
  obtain ⟨A₀, C₀, he, hm⟩ := wg_split hab s hj K hj'
  obtain ⟨t, ht⟩ := wg_cons (a := a) (b := b) s K
  rcases A₀ with _ | ⟨p₀, A₁⟩
  · rw [ht] at he
    simp only [List.nil_append, List.cons.injEq] at he
    exact absurd (congrArg Sigma.fst he.1) hab
  rw [ht, List.cons_append, List.cons.injEq] at he
  refine ⟨⟨a, FreeGroup.of () ^ G⟩ :: A₁, C₀ ++ [⟨b, FreeGroup.of () ^ G'⟩], ?_, ?_⟩
  · simp only [gw, ht, List.tail_cons, he.2, List.cons_append, List.append_assoc]
  · intro p hp ⟨h1, h2⟩
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | hp | hp | rfl
    · exact hab h1
    · exact hm p (List.mem_append_left _ (List.mem_cons_of_mem _ hp)) ⟨h1, h2⟩
    · exact hm p (List.mem_append_right _ hp) ⟨h1, h2⟩
    · apply hjG; rw [← h2, ex_pow]; simp

/-- Powers above the palette are not palette values. -/
private lemma not_range_pow (u : ι → C) {G : ℕ} (hu : ∀ i, (ex (u i)).toAdd.natAbs < G) :
    (FreeGroup.of () ^ G : C) ∉ Set.range u ∧ (FreeGroup.of () ^ G : C)⁻¹ ∉ Set.range u := by
  refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩
  · have := hu i; rw [hi, ex_pow] at this; simp at this
  · have := hu i; rw [hi, map_inv, toAdd_inv, ex_pow] at this; simp at this

/-- The guarded probe word is guarded when its end exponents exceed the palette's. -/
private lemma gw_guarded {a b : Fin r} (hab : a ≠ b) (u : ι → C) (s G G' K : ℕ) (hG : G ≠ 0)
    (hG' : G' ≠ 0) (hu : ∀ i, (ex (u i)).toAdd.natAbs < G)
    (hu' : ∀ i, (ex (u i)).toAdd.natAbs < G') : Guarded u (eval (gw a b s G G' K)) := by
  rw [Guarded, word_eval (gw_val hab s G G' K hG hG')]
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht t' ht' => ?_⟩
  · simp only [gw, List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at ht
    subst ht; exact not_range_pow u hu
  · simp only [gw, List.getLast?_append,
      List.getLast?_singleton, Option.mem_def] at ht
    simp only [Option.some_or, Option.some.injEq] at ht
    subst ht; exact not_range_pow u hu'
  · simp only [gw, List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at ht
    simp only [gw, List.getLast?_append, List.getLast?_singleton,
      Option.mem_def, Option.some_or, Option.some.injEq] at ht'
    subst ht; subst ht'; exact hab

/-- A narrow guarded probe whose marker decodes as any wide word under bounded tests. -/
private lemma guarded_probe (hr : 2 ≤ r) (M V : ℕ) (ι : Type) [Finite ι] :
    ∃ k : ℕ, ∀ u : ι → C, ∃ w₀ : F r, size w₀ ≤ k ∧ Guarded u w₀ ∧
      ∀ (J : Fin V → C) (S : List (F r × F r)), S.length ≤ M → ∀ X : F r, k < size X →
        ∃ (j : ℕ) (d : C → C) (X' : F r), Regular d ∧ (∀ i, d (u i) = u i) ∧
          (∀ i, d (J i) = J i) ∧ (∀ v ∈ vals w₀, d v = v) ∧
          (∀ i, (ex (J i)).toAdd.natAbs ≠ j) ∧ (∀ i, (ex (u i)).toAdd.natAbs < j) ∧
          Once ⟨1, by omega⟩ j (word w₀) ∧
          Lj FreeGroup.of ⟨1, by omega⟩ j X' w₀ = X ∧
          (∀ a, a ≠ 1 → Lj FreeGroup.of ⟨1, by omega⟩ j X' (sub d a) ≠ 1) ∧
          (∀ q ∈ S, Resp (Lj FreeGroup.of ⟨1, by omega⟩ j X' ∘ sub d) q) ∧
          (∀ a, Covers u a → Lj FreeGroup.of ⟨1, by omega⟩ j X' (sub d a) = a) := by
  classical
  let a : Fin r := ⟨0, by omega⟩
  let b : Fin r := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  let _ : Nonempty (Fin r) := ⟨a⟩
  let _ := Fintype.ofFinite ι
  let N := 3 * M + V + 1
  let len := 2 * N + 2
  let Jt := ((ι ⊕ Fin len) ⊕ Fin V) ⊕ More M
  let Z := (Jt ⊕ Jt) ⊕ Fin 3
  let m := Fintype.card Z
  let k := 2 * (3 * m + 3) + 1 + len + 2
  refine ⟨k, fun u => ?_⟩
  let s := ∑ i, (ex (u i)).toAdd.natAbs
  have hus : ∀ i, (ex (u i)).toAdd.natAbs ≤ s := fun i =>
    Finset.single_le_sum (f := fun t => (ex (u t)).toAdd.natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  let G := s + N + 1
  let G' := s + N + 2
  let l := gw a b s G G' N
  have hl : Val l := gw_val hab s G G' N (by omega) (by omega)
  have hlen : l.length = len := by
    simp only [l, gw, List.length_cons, List.length_append, List.length_tail, wg_length]
    simp; omega
  let w := eval l
  obtain ⟨z, hz⟩ := cover_list u l hl (k := len) hlen.le
  have hw : size w ≤ k := by
    rw [size, show word w = l from word_eval hl]
    exact (width_len l).trans (by omega)
  refine ⟨w, hw, gw_guarded hab u s G G' N (by omega) (by omega)
    (fun i => by have := hus i; omega) (fun i => by have := hus i; omega),
    fun J S hS X hX => ?_⟩
  obtain ⟨c, hc⟩ := products S hS
  obtain ⟨d, v, hd, hfix, hv⟩ := compress (Sum.elim (Sum.elim (Sum.elim u z) J) c)
  have hfix' : ∀ i, d (c i) = c i := fun i => hfix (.inr i)
  have hresp : ∀ q ∈ S, Resp (sub d) q := hc d hd.1 (by
    intro i j k he
    rw [he, hfix', hfix', hfix', he])
  obtain ⟨B, hB, hbad⟩ := bad_set d S
  let BJ : Finset ℕ := B ∪ Finset.univ.image (fun i => (ex (J i)).toAdd.natAbs)
  have hBJ : BJ.card ≤ 3 * M + V := by
    refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin V)))
      (f := fun i => (ex (J i)).toAdd.natAbs)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨j, hj, hn⟩ : ∃ j ∈ Finset.Ioc s (s + N), j ∉ BJ := by
    by_contra! he
    have h := Finset.card_le_card (show Finset.Ioc s (s + N) ⊆ BJ from fun x h => he _ h)
    rw [Nat.card_Ioc] at h
    omega
  rw [Finset.mem_Ioc] at hj
  have hnB : j ∉ B := fun h => hn (Finset.mem_union_left _ h)
  have hnJ : ∀ i, (ex (J i)).toAdd.natAbs ≠ j := fun i h =>
    hn (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩))
  have ho : Once b j l := gw_once hab s G G' N (by omega) (by omega) hj.1 hj.2 (by omega)
  obtain ⟨X', hX', he⟩ := solve_large (m := m) (y := X) ho (by rw [hlen]; omega)
  have hdw : sub d w = w := sub_fixes hz (fun i => by
    rcases i with i | i
    · exact hfix (.inl (.inl (.inl i)))
    · exact hfix (.inl (.inl (.inr i))))
  refine ⟨j, d, X', hd, fun i => hfix (.inl (.inl (.inl i))), fun i => hfix (.inl (.inr i)),
    ?_, hnJ, fun i => (hus i).trans_lt hj.1, by rwa [show word w = l from word_eval hl], he, ?_,
    fun q hq => hbad j (by omega) hnB b X' _ hq (hresp q hq), ?_⟩
  · intro t ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    obtain ⟨p, hp⟩ := mem_range_of_covers hz q hq
    rw [← hp]
    rcases p with p | p
    · exact hfix (.inl (.inl (.inl p)))
    · exact hfix (.inl (.inl (.inr p)))
  · intro x hx
    exact decode_ne b j X' hX' (size_sub hd hv x) (sub_ne _ hd hx)
  · intro x hx
    have hu : ∀ i, d (u i) = u i := fun i => hfix (.inl (.inl (.inl i)))
    rw [sub_fixes hx hu]
    exact fixes_Lj hx b j (fun i => (hus i).trans_lt hj.1) X'

/-- A compression fixing every syllable value fixes the element. -/
private lemma sub_fix_vals {d : C → C} {x : F r} (h : ∀ q ∈ word x, d q.2 = q.2) :
    sub d x = x := by
  unfold sub
  conv_rhs => rw [← syl_prod x]
  exact pr_congr fun q hq => by rw [h q hq]

/-- The exponent sum computes every word in one indeterminate. -/
private lemma lift_eq_zpow (Z : F r) (v : F 1) : FreeGroup.lift (fun _ => Z) v = Z ^ expo v := by
  have h : (zpowersHom (F r) Z).comp
      (FreeGroup.lift fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ)) =
      FreeGroup.lift (fun _ => Z) := by
    ext i
    simp
  rw [← h, MonoidHom.comp_apply, zpowersHom_apply]
  rfl

/-- Specializing is the product over the blocks, each power of the indeterminate evaluated. -/
private lemma specialize_eq_prod (Z : F r) (w : Diagram.Formal r 1) :
    Diagram.specialize (fun _ => Z) w = ((Merz.syl w).map fun s => match s with
      | ⟨false, a⟩ => a
      | ⟨true, v⟩ => Z ^ expo v).prod := by
  conv_lhs => rw [← Merz.pr_syl w]
  unfold Merz.pr
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  obtain ⟨i, x⟩ := s
  cases i with
  | false => exact Diagram.specialize_base _ x
  | true =>
    change Diagram.specialize (fun _ => Z) (Diagram.vars r 1 x) = Z ^ expo x
    rw [Diagram.specialize, Diagram.vars, Monoid.CoprodI.lift_of]
    exact lift_eq_zpow Z x

private lemma one_mem_joinVals [Finite ι] (u : ι → C) (Y : F r) : (1 : C) ∈ joinVals u Y := by
  classical
  exact Finset.mem_image.mpr ⟨(1, 1, 1), by simp, by simp⟩

private lemma ne_one_of_once {b : Fin r} {j : ℕ} {Y : F r} (h : Once b j (word Y)) : Y ≠ 1 := by
  rintro rfl
  obtain ⟨_, A, C', he, _⟩ := h
  rw [word_one] at he
  simp at he

/-- Marker substitution commutes with guarded specializations avoiding palette and joins. -/
private lemma commutes_of_pr [Finite ι] {u : ι → C} {Y : F r} (hY : Guarded u Y) (hY1 : Y ≠ 1)
    (b : Fin r) {j : ℕ}
    (hj0 : 0 < j) (X' : F r) (hj : ∀ i, (ex (u i)).toAdd.natAbs < j)
    (hJ : ∀ x ∈ joinVals u Y, ∀ y ∈ joinVals u Y, (ex (x * y)).toAdd.natAbs ≠ j) :
    Commutes u b j X' Y := by
  intro w hw
  have hJ1 : ∀ x ∈ joinVals u Y, (ex x).toAdd.natAbs ≠ j := fun x hx => by
    simpa using hJ x hx 1 (one_mem_joinVals u Y)
  have hmul : ∀ i x y, x ∈ joinVals u Y → y ∈ joinVals u Y →
      fj FreeGroup.of b (j : ℤ) X' i (x * y) =
        fj FreeGroup.of b (j : ℤ) X' i x * fj FreeGroup.of b (j : ℤ) X' i y := by
    intro i x y hx hy
    apply fj_mul
    have h1 := hJ1 x hx
    have h2 := hJ1 y hy
    have h3 := hJ x hx y hy
    rw [map_mul, toAdd_mul] at h3
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega
  have h := pr_word_specialize hY hY1 hw (fj FreeGroup.of b (j : ℤ) X')
    (fj_inv FreeGroup.of b (by exact_mod_cast hj0) X') hmul
  change pr (fj FreeGroup.of b (j : ℤ) X') (word (Diagram.specialize (fun _ => Y) w)) = _
  rw [h, specialize_eq_prod]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  obtain ⟨i, x⟩ := s
  cases i with
  | false =>
    have hx : Covers u x := hw x hs
    exact fixes_Lj hx b j hj X'
  | true => rfl

private lemma pos_of_once {b : Fin r} {j : ℕ} {l : Word r} (h : Once b j l) : 0 < j := by
  obtain ⟨hv, A, B, e, _⟩ := h
  have hne := hv.1 ⟨b, FreeGroup.of () ^ j⟩ (by rw [e]; simp)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact absurd (pow_zero _) hne
  · exact hj

/-- For `r ≥ 2`, there is a guarded word `w₀` of bounded width such that, for any `M` products and
any wide `X`, a map respecting these products and fixing the covered elements sends the value at
`w₀` of every covered word in one indeterminate to its value at `X`. -/
lemma oneVar_probe (hr : 2 ≤ r) (M : ℕ) (ι : Type) [Finite ι] :
    ∃ k : ℕ, ∀ u : ι → C, ∃ w₀ : F r, size w₀ ≤ k ∧ Guarded u w₀ ∧
      ∀ S : List (F r × F r), S.length ≤ M → ∀ X : F r, k < size X →
        ∃ L : F r → F r, L 1 = 1 ∧ (∀ a, a ≠ 1 → L a ≠ 1) ∧ (∀ q ∈ S, Resp L q) ∧
          (∀ a, Covers u a → L a = a) ∧
          ∀ w : Diagram.Formal r 1, Diagram.Over u w →
            L (Diagram.specialize (fun _ => w₀) w) = Diagram.specialize (fun _ => X) w := by
  classical
  let _ := Fintype.ofFinite ι
  let V := ((Fintype.card ι + 5) ^ 3) ^ 2
  obtain ⟨k, hk⟩ := guarded_probe hr M V ι
  refine ⟨k, fun u => ?_⟩
  obtain ⟨w₀, hsize, hg, H⟩ := hk u
  refine ⟨w₀, hsize, hg, fun S hS X hX => ?_⟩
  let P : Finset C := ((joinVals u w₀) ×ˢ (joinVals u w₀)).image fun q => q.1 * q.2
  have hP : P.card ≤ V := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product,
      show V = (Fintype.card ι + 5) ^ 3 * (Fintype.card ι + 5) ^ 3 from sq _]
    exact Nat.mul_le_mul (card_joinVals u w₀) (card_joinVals u w₀)
  let l := P.toList
  have hl : l.length ≤ V := by rw [Finset.length_toList]; exact hP
  let J : Fin V → C := fun i => (l[i.val]?).getD 1
  have hJ : ∀ v ∈ P, ∃ i, J i = v := by
    intro v hv
    have hmem : v ∈ l := Finset.mem_toList.mpr hv
    refine ⟨⟨l.idxOf v, (List.idxOf_lt_length_of_mem hmem).trans_le hl⟩, ?_⟩
    change (l[l.idxOf v]?).getD 1 = v
    rw [List.getElem?_idxOf hmem]; rfl
  have hpair : ∀ x ∈ joinVals u w₀, ∀ y ∈ joinVals u w₀, x * y ∈ P := fun x hx y hy =>
    Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
  obtain ⟨j, d, X', hd, hdu, hdJ, hdw, hJj, hju, ho, he, hne, hresp, hcov⟩ := H J S hS X hX
  have hj0 : 0 < j := pos_of_once ho
  refine ⟨Lj FreeGroup.of ⟨1, by omega⟩ j X' ∘ sub d, ?_, hne, hresp, hcov, fun w hw => ?_⟩
  · simp only [Function.comp_apply, sub_one, Lj_one]
  · have hsub : sub d (Diagram.specialize (fun _ => w₀) w) =
        Diagram.specialize (fun _ => w₀) w := by
      refine sub_fix_vals fun q hq => ?_
      rcases word_specialize_mem hg (ne_one_of_once ho) hw q hq with ⟨a, ha, hqa⟩ | h | h | h
      · obtain ⟨m, hm, rfl⟩ := hw a ha
        rw [word, syl_ev _ _ hm] at hqa
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hqa
        exact hdu p.2
      · exact hdw _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, h, rfl⟩))
      · rw [word_inv, rev] at h
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
        have hs' : s.2 ∈ vals w₀ :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, List.mem_reverse.mp hs, rfl⟩)
        simp only [flip]
        rw [hd.1, hdw _ hs']
      · obtain ⟨i, hi⟩ := hJ q.2 (by simpa using hpair q.2 h 1 (one_mem_joinVals u w₀))
        rw [← hi]; exact hdJ i
    simp only [Function.comp_apply, hsub]
    rw [commutes_of_pr hg (ne_one_of_once ho) _ hj0 X' hju (fun x hx y hy => ?_) w hw, he]
    obtain ⟨i, hi⟩ := hJ _ (hpair x hx y hy)
    rw [← hi]; exact hJj i

end Palette.Internal
