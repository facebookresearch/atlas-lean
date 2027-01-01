/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellGeomMain
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Short certified macro plans for GENERALIZED FREECELL

In a well-formed task, a reversible segment starting from a state reached up to order has a
polynomially short macro replacement ending up to order (`geom_main`, `geom_fibre`,
`twin_lift_gen`). A feasible well-formed task therefore has a macro plan of polynomial encoding
length.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open List Relation MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding

private theorem drop_perm {w c : ℕ} {t s : State} {x : Card} (h : Drop w c t x s) (hs : s ≠ t) :
    cardsOf s ~ cardsOf t ++ [x] := by
  obtain ⟨T, F⟩ := t
  rcases h with ⟨A, B, h1, -, rfl⟩ | ⟨P, Q, h1, -, rfl⟩ | ⟨P, Q, q, h1, -, rfl⟩ | ⟨-, rfl⟩
  · simp only at h1; subst h1
    rw [perm_iff_count]; intro y; simp only [cardsOf, count_append, count_cons, count_nil]; omega
  · simp only at h1; subst h1
    rw [perm_iff_count]; intro y
    simp only [cardsOf, flatten_append, flatten_cons, count_append, count_cons, count_nil]
    omega
  · simp only at h1; subst h1
    rw [perm_iff_count]; intro y
    simp only [cardsOf, flatten_append, flatten_cons, count_append, count_cons, count_nil]
    omega
  · exact absurd rfl hs

private theorem rev_cards {i : FreeCellInstance} {a b : State} (h : Rev i a b) :
    cardsOf b ~ cardsOf a := by
  obtain ⟨⟨x, t, hp, hd⟩, hpot⟩ := h
  have hne : b ≠ t := by
    have := pot_pickup hp
    rintro rfl; omega
  exact (drop_perm hd hne).trans (pickup_keeps hp).1

private theorem rev_reach_cards {i : FreeCellInstance} {a b : State}
    (h : ReflTransGen (Rev i) a b) : cardsOf b ~ cardsOf a := by
  induction h with
  | refl => exact .refl _
  | tail _ hm ih => exact (rev_cards hm).trans ih

/- Macro steps are realised by moves that keep the potential, up to the order of piles and
cells. -/
private theorem macro_reach_rev {i : FreeCellInstance} {B : ℕ} {s y : State}
    (h : ReflTransGen (MacroRel i B) s y) : ∃ y₀, ReflTransGen (Rev i) s y₀ ∧ Equiv y y₀ := by
  induction h with
  | refl => exact ⟨s, .refl, ⟨.refl _, .refl _⟩⟩
  | tail _ hm ih =>
    obtain ⟨u₀, hu, eu⟩ := ih
    obtain ⟨y', hm', ey⟩ := macroRel_equiv eu hm
    obtain ⟨t, et, ht⟩ := macroRel_rev hm'
    exact ⟨t, hu.trans ht, ey.trans et⟩

/- In a well-formed task, macro steps from a state reached up to order preserve its card
multiset, with no repeats, suits below `4` and values in `1, …, n`. -/
private theorem macro_cards {i : FreeCellInstance} (hw : WellFormed i) {s y : State}
    (hs : ReachEq i s) {B : ℕ} (h : ReflTransGen (MacroRel i B) s y) :
    cardsOf y ~ cardsOf s ∧ (cardsOf y).Nodup ∧
      ∀ z ∈ cardsOf y, z.1 < 4 ∧ 1 ≤ z.2 ∧ z.2 ≤ i.1 := by
  obtain ⟨y₀, hr, ey⟩ := macro_reach_rev h
  have hys : cardsOf y ~ cardsOf s :=
    ((ey.1.flatten).append ey.2).trans (rev_reach_cards hr)
  obtain ⟨t₀, h₀, e₀⟩ := hs
  have hst : cardsOf s ~ cardsOf t₀ := ((e₀.1.flatten).append e₀.2).symm
  have hsub : cardsOf y <+~ i.2.2.2.flatten :=
    (hys.trans hst).subperm.trans (reach_keeps hw h₀).1
  obtain ⟨-, hnd, hmem⟩ := perm_deck_iff.1 hw.2.2
  obtain ⟨l', hp, hsl⟩ := hsub
  exact ⟨hys, hp.nodup_iff.1 (hsl.nodup hnd), fun z hz => hmem z (hsl.subset (hp.mem_iff.2 hz))⟩

private theorem chain_steps {i : FreeCellInstance} {B : ℕ} {P : Polynomial ℕ}
    (hP : ∀ e : MStep, (bitEncode e).length ≤ P.eval (bitEncode (mapStep forgetCard e)).length) :
    ∀ (s : State) (l : List State), (s :: l).IsChain (MacroRel i B) →
      ∃ st : List MStep, PathOK i s l st ∧
        ∀ e ∈ st, (bitEncode e).length ≤ P.eval B + (bitEncode moveStep).length
  | s, [], _ => ⟨[], ⟨rfl, by simp⟩, by simp⟩
  | s, b :: r, h => by
    obtain ⟨hsb, hr⟩ := isChain_cons_cons.1 h
    obtain ⟨st, hp, hb⟩ := chain_steps hP b r hr
    rcases hsb with hrev | ⟨e, hk, ht, he⟩
    · refine ⟨moveStep :: st, ?_, ?_⟩
      · simp only [PathOK, zip_cons_cons, all_cons, Bool.and_eq_true, length_cons] at hp ⊢
        refine ⟨by omega, ?_, hp.2⟩
        simp only [stepB, ↓reduceIte, decide_eq_true_eq]
        exact mem_succs.2 hrev.1
      · intro e' he'
        rcases mem_cons.1 he' with rfl | he'
        · omega
        · exact hb e' he'
    · refine ⟨e :: st, ?_, ?_⟩
      · simp only [PathOK, zip_cons_cons, all_cons, Bool.and_eq_true, length_cons] at hp ⊢
        refine ⟨by omega, ?_, hp.2⟩
        simp only [stepB, hk, ↓reduceIte]
        exact ht
      · intro e' he'
        rcases mem_cons.1 he' with rfl | he'
        · exact (hP e').trans ((TM2Composition.eval_mono P he).trans (by omega))
        · exact hb e' he'

/- A short path of macro steps gives valid step records whose encodings are bounded through the
twin-forgetting bound of `encode_step_le`. -/
private theorem rwithin_pathOK {i : FreeCellInstance} {B k : ℕ} {P : Polynomial ℕ}
    (hP : ∀ e : MStep, (bitEncode e).length ≤ P.eval (bitEncode (mapStep forgetCard e)).length)
    {s x : State} (h : RWithin (MacroRel i B) k s x) :
    ∃ (l : List State) (st : List MStep), PathOK i s l st ∧
      Equiv x ((s :: l).getLast (cons_ne_nil _ _)) ∧ l.length + 1 ≤ k + 1 ∧
      ∀ e ∈ st, (bitEncode e).length ≤ P.eval B + (bitEncode moveStep).length := by
  obtain ⟨l, y', hh, hl, ex, hc, hb⟩ := h
  rcases l with _ | ⟨a, l⟩
  · simp at hh
  · simp only [head?_cons, Option.some.injEq] at hh
    subst hh
    obtain ⟨st, hp, hst⟩ := chain_steps hP _ l hc
    refine ⟨l, st, hp, ?_, by simpa using hb, hst⟩
    rw [getLast?_eq_some_getLast (cons_ne_nil _ _), Option.some.injEq] at hl
    rw [hl]
    exact ex

private theorem fits_of_equiv {i : FreeCellInstance} {s t : State} (e : Equiv s t)
    (h : Fits i s) : Fits i t :=
  ⟨e.1.length_eq ▸ h.1, e.2.length_eq ▸ h.2⟩

private theorem rwithin_reach {R : State → State → Prop} {k : ℕ} {x y : State}
    (h : RWithin R k x y) : ∃ y', Equiv y y' ∧ ReflTransGen R x y' := by
  refine h.induction (motive := fun _ x y => ∃ y', Equiv y y' ∧ ReflTransGen R x y') ?_ ?_
  · exact fun _ x _ e => ⟨x, e, .refl⟩
  · intro _ _ _ _ hm ih
    obtain ⟨v, ev, hv⟩ := ih
    exact ⟨v, ev, .head hm hv⟩

private theorem rwithin_congr {R : State → State → Prop} {k : ℕ} {x y y' : State}
    (e : Equiv y y') (h : RWithin R k x y') : RWithin R k x y := by
  obtain ⟨l, v, hh, hl, he, hc, hb⟩ := h
  exact ⟨l, v, hh, hl, e.trans he, hc, hb⟩

private theorem cards_equiv {a b : State} (e : Equiv a b) : cardsOf a ~ cardsOf b :=
  (e.1.flatten).append e.2

private theorem fits_rev {i : FreeCellInstance} {s y : State} (hs : Fits i s)
    (h : ReflTransGen (Rev i) s y) : Fits i y := by
  induction h with
  | refl => exact hs
  | tail _ hm ih => exact fits_move ih hm.1

/- **Short certified macro paths.** In a well-formed task, a reversible segment from a state
reached up to order has a macro replacement ending up to order. Its state count is polynomial
in the suit length and each record size is polynomial in the task encoding length. -/
theorem exists_macro_segment : ∃ D : Polynomial ℕ, ∀ i : FreeCellInstance, WellFormed i →
    ∀ s s', ReachEq i s → ReflTransGen (Rev i) s s' →
      ∃ (l : List State) (st : List MStep), PathOK i s l st ∧
        Equiv s' ((s :: l).getLast (cons_ne_nil _ _)) ∧ l.length + 1 ≤ D.eval i.1 ∧
        ∀ e ∈ st, (bitEncode e).length ≤ D.eval (bitEncode i).length := by
  obtain ⟨Dg, Bg, hg⟩ := geom_main
  obtain ⟨P, hP⟩ := encode_step_le
  set K : Polynomial ℕ := 2 * Dg + 2 * Polynomial.X * (2 * (2 * Dg) + 1) with hKdef
  set Q : Polynomial ℕ := P.comp Bg + ((bitEncode moveStep).length : Polynomial ℕ) with hQdef
  refine ⟨K + 1 + Q, fun i hw s s' hs hss' => ?_⟩
  set B := Bg.eval (bitEncode i).length with hB
  set D0 := Dg.eval i.1 with hD0
  have hsym : ∀ {x y}, Fits i x → MacroRel i B x y → MacroRel i B y x :=
    fun hx h => macroRel_symm hx h
  have hfits : ∀ {x y}, Fits i x → MacroRel i B x y → Fits i y :=
    fun hx h => macroRel_fits hx h
  have hflip : ∀ (g : Bool × Fin i.1 → Bool) {x y}, MacroRel i B x y →
      MacroRel i B (flipState i.1 g x) (flipState i.1 g y) :=
    fun g _ _ h => macroRel_flip g h
  have hequiv : ∀ {x x' y}, Equiv x x' → MacroRel i B x y →
      ∃ y', MacroRel i B x' y' ∧ Equiv y y' :=
    fun e h => macroRel_equiv e h
  have hfs : Fits i s := by
    obtain ⟨t, ht, et⟩ := hs
    exact fits_of_equiv et (fits_reach hw ht)
  have hrm : ∀ {y}, ReflTransGen (Rev i) s y → ReflTransGen (MacroRel i B) s y := by
    intro y h
    induction h with
    | refl => exact .refl
    | tail _ hm ih => exact ih.tail (Or.inl hm)
  have hQ : ∀ y, ReflTransGen (MacroRel i B) s y →
      ∃ g : Bool × Fin i.1 → Bool, RWithin (MacroRel i B) (2 * D0) s (flipState i.1 g y) := by
    intro y hy
    obtain ⟨y₀, hy₀, ey⟩ := macro_reach_rev hy
    obtain ⟨t₁, t₂, h1, h2, h12⟩ := hg i hw s y₀ hs hy₀
    have hfy₀ : Fits i y₀ := fits_rev hfs hy₀
    have h2r : RWithin (MacroRel i B) D0 t₂ y₀ := h2.symm hsym hfits hequiv hfy₀
    obtain ⟨u₁, eu₁, hu₁⟩ := rwithin_reach h1
    obtain ⟨u₂, eu₂, hu₂⟩ := rwithin_reach h2
    have hc₁ := macro_cards hw hs hu₁
    have hc₂ := macro_cards hw hs ((hrm hy₀).trans hu₂)
    have c1 : cardsOf t₁ ~ cardsOf s := (cards_equiv eu₁).trans hc₁.1
    have c2 : cardsOf t₂ ~ cardsOf s := (cards_equiv eu₂).trans hc₂.1
    obtain ⟨h, eh⟩ := geom_fibre (n := i.1) (c1.trans c2.symm)
      ((cards_equiv eu₁).nodup_iff.2 hc₁.2.1)
      (fun z hz => hc₁.2.2 z ((cards_equiv eu₁).mem_iff.1 hz)) h12
    have h3 : RWithin (MacroRel i B) D0 t₁ (flipState i.1 h y₀) :=
      (h2r.flip (i := i) hflip h).start hequiv eh.symm
    refine ⟨h, ?_⟩
    have h4 := h1.trans hequiv h3
    rw [show 2 * D0 = D0 + D0 by omega]
    exact rwithin_congr (equiv_flip h ey) h4
  have hmain := twin_lift_gen hsym hfits hflip hequiv hfs (2 * D0) hQ s' (hrm hss')
  obtain ⟨l, st, hp, he, hl, hb⟩ := rwithin_pathOK hP hmain
  have hK : K.eval i.1 = 2 * D0 + 2 * i.1 * (2 * (2 * D0) + 1) := by
    simp [hKdef, hD0]
  have hQe : Q.eval (bitEncode i).length = P.eval B + (bitEncode moveStep).length := by
    simp [hQdef, hB]
  refine ⟨l, st, hp, he, ?_, ?_⟩
  · simp only [Polynomial.eval_add, Polynomial.eval_one, hK]
    omega
  · intro e he'
    have := hb e he'
    simp only [Polynomial.eval_add, Polynomial.eval_one, hQe]
    omega

private theorem headD_reverse_cons (x : State) (xs : List State) (d : State) :
    (x :: xs).reverse.headD d = (x :: xs).getLast (cons_ne_nil _ _) := by
  rw [headD_eq_head?_getD, head?_reverse, getLast?_eq_some_getLast (cons_ne_nil _ _)]
  rfl

/- **A feasible well-formed task has a macro plan of polynomial encoding length.** -/
theorem exists_short_macro_plan : ∃ P : Polynomial ℕ, ∀ i : FreeCellInstance, WellFormed i →
    FreeCellFeasible i → ∃ m : MCert, macroPlanB i m = true ∧
      (bitEncode m).length ≤ P.eval (bitEncode i).length := by
  obtain ⟨D, hD⟩ := exists_macro_segment
  refine ⟨2 * ((8 * Polynomial.X + 1) * (D + 1) * (2 * (6 * Polynomial.X + 1) + 1)) + 1 +
    (8 * Polynomial.X + 1) * (D + 1) * (2 * (D + ((bitEncode moveStep).length : Polynomial ℕ)) + 1),
    fun i hw hf => ?_⟩
  have h0 : ReachEq i (i.2.2.2, []) := ⟨_, .refl, ⟨.refl _, .refl _⟩⟩
  obtain ⟨l, st, hp, hg, hl, hb⟩ :=
    macro_short_from (hD i hw) (8 * i.1) (i.2.2.2, []) h0 (pot_init_le hw) hf
  refine ⟨((i.2.2.2, []) :: l, st), ?_, ?_⟩
  · simp only [macroPlanB, Bool.and_eq_true, isEmpty_cons, Bool.not_false, decide_eq_true_eq,
      headD_cons, tail_cons, length_cons, headD_reverse_cons, hg, true_and]
    exact ⟨by rw [hp.1], hp.2⟩
  · set x := (bitEncode i).length
    have hn : i.1 ≤ x := suit_le_encode hw
    have hDn : D.eval i.1 ≤ D.eval x := TM2Composition.eval_mono D hn
    have hA : l.length + 1 ≤ (8 * x + 1) * (D.eval x + 1) :=
      hl.trans (Nat.mul_le_mul (by omega) (by omega))
    have h1 := PolyRaw.length_encode_list_le ((i.2.2.2, []) :: l) (6 * x + 1)
      fun s hs => len_encode_reachEq hw (hp.reach_all h0 s hs)
    have h2 := PolyRaw.length_encode_list_le st (D.eval x + (bitEncode moveStep).length)
      fun e he => (hb e he).trans (by omega)
    have h1' : ((i.2.2.2, []) :: l).length * (2 * (6 * x + 1) + 1) ≤
        (8 * x + 1) * (D.eval x + 1) * (2 * (6 * x + 1) + 1) :=
      Nat.mul_le_mul_right _ (by simpa using hA)
    have h2' : st.length * (2 * (D.eval x + (bitEncode moveStep).length) + 1) ≤
        (8 * x + 1) * (D.eval x + 1) * (2 * (D.eval x + (bitEncode moveStep).length) + 1) :=
      Nat.mul_le_mul_right _ (by rw [hp.1]; omega)
    rw [PolyRaw.length_encode_prod]
    dsimp only
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
      Polynomial.eval_one, Polynomial.eval_natCast, Nat.cast_id]
    omega


end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
