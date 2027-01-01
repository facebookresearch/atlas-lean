/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MonochromaticCliqueFixedKMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.GraphTheory.CliqueFreeEdgeRamseyErdosProblem924

/-!
# SAT reduces to avoiding monochromatic cliques of fixed order

A pair of disjoint edges can be forced to agree by successively joining them to
`k - 2` clique-free Ramsey graphs. This lets a complete graph on `k` vertices test
that four Boolean signals are not all equal. Six such tests per edge encode
three-colorability. Only the edges carrying signals are shared between gadgets.

The theorem `satDec_polyManyOneRed_monochromaticCliqueFixedK` uses the polynomial-time
map to well-formed graph instances from `GraphColoring.Hardness`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MonochromaticCliqueFixedK

open SimpleGraph Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding BitstringEncoding
open MathlibExt.GraphTheory.CliqueFreeEdgeRamseyErdosProblem924Wanted

variable {V W T I : Type} {k m : ℕ}

private abbrev Paint (V : Type) := V → V → Bool

private def Sym (c : Paint V) := ∀ x y, c x y = c y x

private def Mono (G : SimpleGraph V) (c : Paint V) (b : Bool) (n : ℕ) :=
  ∃ f : Fin n → V, ∀ i j, i ≠ j → G.Adj (f i) (f j) ∧ c (f i) (f j) = b

private def Good (k : ℕ) (G : SimpleGraph V) (c : Paint V) :=
  Sym c ∧ ∀ b, ¬Mono G c b k

private def pull (f : V → W) (d : Paint W) : Paint V := fun x y => d (f x) (f y)

private theorem restrict {G : SimpleGraph V} {H : SimpleGraph W} {d : Paint W}
    (hd : Good k H d) (f : V → W) (h : ∀ x y, G.Adj x y → H.Adj (f x) (f y)) :
    Good k G (pull f d) := by
  refine ⟨fun x y => hd.1 _ _, fun b => ?_⟩
  rintro ⟨g, hg⟩
  exact hd.2 b ⟨f ∘ g, fun i j hij => ⟨h _ _ (hg i j hij).1, (hg i j hij).2⟩⟩

private theorem free_iff (G : SimpleGraph V) (n : ℕ) :
    G.CliqueFree n ↔ ¬∃ f : Fin n → V, ∀ i j, i ≠ j → G.Adj (f i) (f j) := by
  rw [cliqueFree_iff_free_top_fin]
  constructor
  · rintro h ⟨f, hf⟩
    have hi : Function.Injective f := fun i j e => by_contra fun hij => (hf i j hij).ne e
    exact h ⟨⟨⟨f, fun {i j} a => hf i j a⟩, hi⟩⟩
  · rintro h ⟨f⟩
    exact h ⟨f, fun _ _ a => f.toHom.map_adj a⟩

private theorem split_iff (G : SimpleGraph V) :
    (∃ A : SimpleGraph V, A ≤ G ∧ A.CliqueFree k ∧ (G \ A).CliqueFree k) ↔
      ∃ c, Good k G c := by
  classical
  constructor
  · rintro ⟨A, -, hA, hB⟩
    refine ⟨fun x y => decide (A.Adj x y), fun x y => by simp only [A.adj_comm], ?_⟩
    rintro b ⟨f, hf⟩
    cases b
    · exact (free_iff _ _).mp hB ⟨f, fun i j h => ⟨(hf i j h).1, of_decide_eq_false (hf i j h).2⟩⟩
    · exact (free_iff _ _).mp hA ⟨f, fun i j h => of_decide_eq_true (hf i j h).2⟩
  · rintro ⟨c, hc⟩
    let A : SimpleGraph V := {
      Adj x y := G.Adj x y ∧ c x y = true
      symm := ⟨fun x y h => ⟨h.1.symm, (hc.1 y x).trans h.2⟩⟩
      loopless := ⟨fun x h => h.1.ne rfl⟩ }
    refine ⟨A, fun _ _ h => h.1, (free_iff _ _).mpr (hc.2 true), (free_iff _ _).mpr ?_⟩
    rintro ⟨f, hf⟩
    apply hc.2 false
    exact ⟨f, fun i j h => ⟨(hf i j h).1, Bool.eq_false_iff.mpr fun he =>
      (hf i j h).2 ⟨(hf i j h).1, he⟩⟩⟩

private def joined (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inr x, .inr y => H.Adj x y
    | _, _ => True
  symm := ⟨by rintro (x | x) (y | y) <;> simp [SimpleGraph.adj_comm]⟩
  loopless := ⟨by rintro (x | x) <;> simp⟩

private def across (c : Paint V) (b : Bool) : Paint (V ⊕ W)
  | .inl x, .inl y => c x y
  | .inr _, .inr _ => b
  | _, _ => !b

private theorem across_safe {G : SimpleGraph V} {H : SimpleGraph W} {c : Paint V} {b : Bool}
    (hk : 2 ≤ k) (hc : ¬Mono G c b k) (hH : H.CliqueFree k)
    (hm : ¬Mono G c (!b) m) :
    ¬Mono (joined G H) (across c b) b k ∧ ¬Mono (joined G H) (across c b) (!b) (m+1) := by
  constructor
  · rintro ⟨f, hf⟩
    let i : Fin k := ⟨0, by omega⟩
    cases hi : f i with
    | inl x =>
      have left (j) : ∃ y, f j = .inl y := by
        by_cases h : i = j
        · exact ⟨x, h ▸ hi⟩
        have a := (hf i j h).2
        cases hj : f j <;> simp [hi, hj, across] at a ⊢
      choose g hg using left
      exact hc ⟨g, fun j l h => by simpa [hg, joined, across] using hf j l h⟩
    | inr x =>
      have right (j) : ∃ y, f j = .inr y := by
        by_cases h : i = j
        · exact ⟨x, h ▸ hi⟩
        have a := (hf i j h).2
        cases hj : f j <;> simp [hi, hj, across] at a ⊢
      choose g hg using right
      exact (free_iff _ _).mp hH ⟨g, fun j l h => by simpa [hg, joined] using (hf j l h).1⟩
  · rintro ⟨f, hf⟩
    have drop : ∃ i, ∀ j, j ≠ i → ∃ y, f j = .inl y := by
      by_cases h : ∃ i x, f i = .inr x
      · obtain ⟨i, x, hi⟩ := h
        refine ⟨i, fun j h => ?_⟩
        have a := (hf j i h).2
        cases hj : f j <;> simp [hi, hj, across] at a ⊢
      · exact ⟨0, fun j _ => by cases hj : f j with
          | inl x => exact ⟨_, rfl⟩
          | inr x => exact (h ⟨_, _, hj⟩).elim⟩
    obtain ⟨i, hi⟩ := drop
    choose g hg using fun j => hi (i.succAbove j) (Fin.succAbove_ne _ _)
    exact hm ⟨g, fun j l h => by
      simpa [hg, joined, across] using hf (i.succAbove j) (i.succAbove l)
        (Fin.succAbove_right_injective.ne h)⟩

private theorem add_point {G : SimpleGraph V} {c : Paint V} {b : Bool} (hs : Sym c)
    (x : V) (f : Fin m → V) (h : ∀ i j, i ≠ j → G.Adj (f i) (f j) ∧ c (f i) (f j) = b)
    (hx : ∀ i, G.Adj x (f i) ∧ c x (f i) = b) : Mono G c b (m + 1) := by
  refine ⟨Fin.cons x f, ?_⟩
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
  · exact fun e => (e rfl).elim
  · exact fun _ => hx _
  · exact fun _ => ⟨(hx _).1.symm, (hs _ _).trans (hx _).2⟩
  · exact fun e => h _ _ (fun a => e (congrArg Fin.succ a))

private theorem same_other : ∀ a b d : Bool, a ≠ b → a ≠ d → b = d := by decide

-- Tag an edge of the new block by its color and, for each old vertex, whether
-- the two edges to it agree. On a homogeneous triangle they must agree.
private theorem block (G : SimpleGraph V) [Finite V] (hk : 4 ≤ k) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.CliqueFree k ∧
      ∀ c, Good k (joined G H) c → ∃ b, Mono (joined G H) c b (k - 1) ∧
        ∃ y, ∀ x, c (.inr y) (.inl x) = !b := by
  classical
  let _ := Fintype.ofFinite V
  let K := Bool × (V → Bool)
  let enc := (Fintype.equivFin K).toEmbedding.trans
    (Fin.castLEEmb (Nat.le_add_right (Fintype.card K) 2))
  obtain ⟨n, H, hh, h⟩ := cliqueFreeEdgeRamseyGraph_holds (Fintype.card K + 2) (k-1)
    (by omega) (by omega)
  refine ⟨n, H, by rwa [Nat.sub_add_cancel (show 1 ≤ k by omega)] at hh, ?_⟩
  intro c hc
  let tag (i j : Fin n) : K :=
    (c (.inr i) (.inr j), fun x => decide (c (.inl x) (.inr i) = c (.inl x) (.inr j)))
  have htag (i j) : tag i j = tag j i := by
    unfold tag
    rw [hc.1 (.inr i) (.inr j)]
    congr 1
    funext x
    simp only [eq_comm]
  obtain ⟨s, hs, a, ha⟩ := h (Sym2.lift ⟨fun i j => enc (tag i j),
    fun i j => congrArg enc (htag i j)⟩)
  simp only [Sym2.lift_mk] at ha
  let f := (s.equivFinOfCardEq hs.card_eq).symm
  let g (i : Fin (k-1)) := (f i).val
  have inj : Function.Injective g := fun _ _ e => f.injective (Subtype.ext e)
  let u : Fin (k-1) := ⟨0, by omega⟩
  let v : Fin (k-1) := ⟨1, by omega⟩
  let w : Fin (k-1) := ⟨2, by omega⟩
  have uv : u ≠ v := by simp [u, v]
  have same (i j) (hij : i ≠ j) : tag (g i) (g j) = tag (g u) (g v) :=
    enc.injective ((ha _ (f i).property _ (f j).property (inj.ne hij)).trans
      (ha _ (f u).property _ (f v).property (inj.ne uv)).symm)
  let b := (tag (g u) (g v)).1
  let r (i) : V ⊕ Fin n := .inr (g i)
  have mono (i j) (hij : i ≠ j) : (joined G H).Adj (r i) (r j) ∧ c (r i) (r j) = b :=
    ⟨hs.isClique (f i).property (f j).property (inj.ne hij), congrArg Prod.fst (same i j hij)⟩
  refine ⟨b, ⟨r, mono⟩, g u, fun x => ?_⟩
  let d (i) := c (.inl x) (r i)
  have eqs (i j) (hij : i ≠ j) : d i = d j ↔ d u = d v := by
    have he := congrFun (congrArg Prod.snd (same i j hij)) x
    exact decide_eq_decide.mp he
  have huv : d u = d v := by
    have a₁ := eqs u w (by simp [u, w])
    have a₂ := eqs v w (by simp [v, w])
    by_contra hne
    exact hne (same_other (d w) _ _ (Ne.symm (mt a₁.mp hne)) (Ne.symm (mt a₂.mp hne)))
  rw [hc.1]
  change d u = !b
  apply Bool.eq_not_of_ne
  intro e
  apply hc.2 b
  rw [← Nat.sub_add_cancel (show 1 ≤ k by omega)]
  exact add_point hc.1 (.inl x) r mono fun i => ⟨trivial,
    (show d i = d u from if hi : i = u then hi ▸ rfl else (eqs i u hi).mpr huv).trans e⟩

private def wires (T : Type) : SimpleGraph (T × Bool) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private theorem wires_free (T : Type) (hk : 3 ≤ k) : (wires T).CliqueFree k := by
  rw [free_iff]
  rintro ⟨f, hf⟩
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  let l : Fin k := ⟨2, by omega⟩
  have a := (hf i j (by simp [i, j])).2
  have b := (hf i l (by simp [i, l])).2
  have d := (hf j l (by simp [j, l])).2
  exact d (same_other _ _ _ a b)

private def signal (p : T × Bool → V) (c : Paint V) (t : T) := c (p (t, false)) (p (t, true))

private def Ports (G : SimpleGraph V) (p : T × Bool → V) :=
  Function.Injective p ∧ ∀ x y, G.Adj (p x) (p y) ↔ (wires T).Adj x y

-- Each block raises the forced clique size in both colors by one, up to k.
private theorem sender_aux (hk : 4 ≤ k) (m : ℕ) (hm : m + 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (p : Bool × Bool → V), Ports G p ∧
      (∀ c, Good k G c → signal p c false ≠ signal p c true → ∀ b, Mono G c b (m+2)) ∧
      ∀ b, ∃ c, Sym c ∧ ¬Mono G c b k ∧ ¬Mono G c (!b) (m+2) ∧ ∀ t, signal p c t = b := by
  induction m with
  | zero =>
    refine ⟨_, inferInstanceAs (Fintype (Bool × Bool)), wires Bool, id, ⟨Function.injective_id,
      fun _ _ => Iff.rfl⟩, ?_, ?_⟩
    · intro c hc hd b
      obtain ⟨t, ht⟩ : ∃ t, signal id c t = b := by
        by_cases h : signal id c false = b
        · exact ⟨false, h⟩
        exact ⟨true, same_other _ _ _ hd h⟩
      refine ⟨fun i => (t, decide (i.val = 1)), ?_⟩
      intro i j
      have cases₂ : ∀ a : Fin (0 + 2), a = 0 ∨ a = 1 := by decide
      have hi := cases₂ i
      have hj := cases₂ j
      change c (t, false) (t, true) = b at ht
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        simp [wires, ht, hc.1 (t, true) (t, false)]
    · intro b
      refine ⟨fun _ _ => b, fun _ _ => rfl, ?_, ?_, fun _ => rfl⟩
      · rintro ⟨f, hf⟩
        exact (free_iff _ _).mp (wires_free Bool (by omega : 3 ≤ k)) ⟨f, fun i j h =>
          (hf i j h).1⟩
      · rintro ⟨f, hf⟩
        simpa using (hf 0 1 (by decide)).2
  | succ m ih =>
    obtain ⟨V, inst, G, p, hp, force, fill⟩ := ih (by omega)
    obtain ⟨n, H, hH, hb⟩ := block G hk
    refine ⟨V ⊕ Fin n, inferInstance, joined G H, Sum.inl ∘ p,
      ⟨Sum.inl_injective.comp hp.1, hp.2⟩, ?_, ?_⟩
    · intro c hc hd a
      have old := force _ (restrict (G := G) hc Sum.inl (fun _ _ h => h)) hd
      obtain ⟨b, ⟨f, hf⟩, y, hy⟩ := hb c hc
      obtain ⟨g, hg⟩ := old (!b)
      have more : Mono (joined G H) c (!b) (m+2+1) :=
        add_point hc.1 (.inr y) (Sum.inl ∘ g) hg (fun i => ⟨trivial, hy _⟩)
      have lt : m+2+1 < k := by
        by_contra! h
        exact hc.2 (!b) (by rwa [show k = m+2+1 by omega])
      by_cases e : a = b
      · subst a
        have le : m.succ + 2 ≤ k - 1 := by omega
        exact ⟨f ∘ Fin.castLE le, fun i j h => hf _ _ ((Fin.castLE_injective le).ne h)⟩
      · rwa [Bool.eq_not_of_ne e]
    · intro b
      obtain ⟨c, hc, hg, hm, he⟩ := fill b
      have ha := across_safe (by omega : 2 ≤ k) hg hH hm
      refine ⟨across c b, ?_, ha.1, ha.2, he⟩
      rintro (x | x) (y | y) <;> simp [across, hc _ _]

/-! ### Joining gadgets along an induced matching -/

section Glue

variable {G : SimpleGraph V} {H : SimpleGraph W} {p : T × Bool → W}
  {q : I → T × Bool → V}

-- A port is identified with its site. Other vertices carry a private copy index.
private noncomputable def place (p : T × Bool → W) (q : I → T × Bool → V)
    (i : I) (w : W) : V ⊕ I × W := by
  classical
  exact if h : ∃ t, p t = w then .inl (q i h.choose) else .inr (i, w)

private theorem place_port (hp : Ports H p) (q : I → T × Bool → V) (i : I) (t : T × Bool) :
    place p q i (p t) = .inl (q i t) := by
  have h : ∃ u, p u = p t := ⟨t, rfl⟩
  simp only [place, dite_eq_left h, hp.1 h.choose_spec]

private theorem place_left {i : I} {w : W} {v : V} (e : place p q i w = .inl v) :
    ∃ t, p t = w ∧ q i t = v := by
  unfold place at e
  split at e
  · rename_i h
    exact ⟨_, h.choose_spec, Sum.inl.inj e⟩
  · contradiction

private theorem place_right {i j : I} {x y : W} (e : place p q i x = .inr (j, y)) :
    i = j ∧ x = y := by
  unfold place at e
  split at e
  · contradiction
  · simpa using e

private theorem place_inj (p : T × Bool → W) (hq : ∀ i, Ports G (q i)) (i : I) :
    Function.Injective (place p q i) := by
  intro x y e
  cases h : place p q i y with
  | inl v =>
    obtain ⟨a, rfl, ha⟩ := place_left (e.trans h)
    obtain ⟨b, rfl, hb⟩ := place_left h
    rw [(hq i).1 (ha.trans hb.symm)]
  | inr z => exact (place_right (e.trans h)).2.trans (place_right h).2.symm

private def paste (p : T × Bool → W) (q : I → T × Bool → V)
    (R : V → V → Prop) (S : I → W → W → Prop) (x y : V ⊕ I × W) : Prop :=
  (∃ a b, x = .inl a ∧ y = .inl b ∧ R a b) ∨
    ∃ i a b, x = place p q i a ∧ y = place p q i b ∧ S i a b

private theorem paste_symm {R : V → V → Prop} {S : I → W → W → Prop}
    (hr : ∀ a b, R a b → R b a) (hs : ∀ i a b, S i a b → S i b a)
    {x y} (h : paste p q R S x y) : paste p q R S y x := by
  rcases h with ⟨a, b, rfl, rfl, h⟩ | ⟨i, a, b, rfl, rfl, h⟩
  · exact .inl ⟨b, a, rfl, rfl, hr _ _ h⟩
  · exact .inr ⟨i, b, a, rfl, rfl, hs i _ _ h⟩

private theorem paste_left {R : V → V → Prop} {S : I → W → W → Prop}
    (h : ∀ i t u, R (q i t) (q i u) ↔ S i (p t) (p u)) (a b : V) :
    paste p q R S (.inl a) (.inl b) ↔ R a b := by
  refine ⟨?_, fun ha => .inl ⟨_, _, rfl, rfl, ha⟩⟩
  rintro (⟨x, y, hx, hy, e⟩ | ⟨i, x, y, hx, hy, e⟩)
  · rwa [Sum.inl.inj hx, Sum.inl.inj hy]
  obtain ⟨t, rfl, rfl⟩ := place_left hx.symm
  obtain ⟨u, rfl, rfl⟩ := place_left hy.symm
  exact (h _ _ _).mpr e

private theorem paste_cell (hq : ∀ i, Ports G (q i)) {R : V → V → Prop}
    {S : I → W → W → Prop} (h : ∀ i t u, R (q i t) (q i u) ↔ S i (p t) (p u))
    (i : I) (a b : W) : paste p q R S (place p q i a) (place p q i b) ↔ S i a b := by
  refine ⟨fun e => ?_, fun ha => .inr ⟨_, _, _, rfl, rfl, ha⟩⟩
  cases ha : place p q i a <;> cases hb : place p q i b
  · rw [ha, hb, paste_left h] at e
    obtain ⟨t, rfl, rfl⟩ := place_left ha
    obtain ⟨u, rfl, rfl⟩ := place_left hb
    exact (h _ _ _).mp e
  all_goals
    rcases e with ⟨x, y, hx, hy, _⟩ | ⟨j, x, y, hx, hy, e⟩
    · first | rw [ha] at hx; contradiction | rw [hb] at hy; contradiction
    · have ji : j = i := by
        first | exact (place_right (hx.symm.trans ha)).1.trans (place_right ha).1.symm
              | exact (place_right (hy.symm.trans hb)).1.trans (place_right hb).1.symm
      subst j
      rwa [place_inj p hq i hx, place_inj p hq i hy]

private def glue (H : SimpleGraph W) (p : T × Bool → W) (hq : ∀ i, Ports G (q i)) :
    SimpleGraph (V ⊕ I × W) where
  Adj := paste p q G.Adj (fun _ => H.Adj)
  symm := ⟨fun _ _ => paste_symm (fun _ _ h => h.symm) (fun _ _ _ h => h.symm)⟩
  loopless := ⟨by
    intro x e
    rcases e with ⟨a, b, rfl, h, ab⟩ | ⟨i, a, b, rfl, h, ab⟩
    · exact ab.ne (Sum.inl.inj h)
    · exact ab.ne (place_inj p hq i h)⟩

private theorem glue_left (hp : Ports H p) (hq : ∀ i, Ports G (q i)) (x y) :
    (glue H p hq).Adj (.inl x) (.inl y) ↔ G.Adj x y :=
  paste_left (fun i a b => ((hq i).2 a b).trans (hp.2 a b).symm) x y

private theorem glue_cell (hp : Ports H p) (hq : ∀ i, Ports G (q i)) (i x y) :
    (glue H p hq).Adj (place p q i x) (place p q i y) ↔ H.Adj x y :=
  paste_cell hq (fun i a b => ((hq i).2 a b).trans (hp.2 a b).symm) i x y

-- A clique meeting a private vertex lies entirely in its copy. A clique of
-- shared vertices was already present in the base graph.
private theorem glue_good (hk : 2 ≤ k) (hp : Ports H p) (hq : ∀ i, Ports G (q i))
    {d : Paint (V ⊕ I × W)}
    (hs : Sym d) (h₀ : Good k G (pull Sum.inl d))
    (hi : ∀ i, Good k H (pull (place p q i) d)) : Good k (glue H p hq) d := by
  refine ⟨hs, ?_⟩
  rintro b ⟨f, hf⟩
  by_cases h : ∃ a i w, f a = .inr (i, w)
  · obtain ⟨a, i, w, ha⟩ := h
    obtain ⟨z, hz⟩ : ∃ z, z ≠ a := by
      by_contra! hn
      have e := (hn ⟨0, by omega⟩).trans (hn ⟨1, by omega⟩).symm
      simp at e
    have mem (l) (hl : a ≠ l) : ∃ x y, f a = place p q i x ∧ f l = place p q i y := by
      rcases (hf a l hl).1 with ⟨_, _, e, _⟩ | ⟨j, x, y, e, g, _⟩
      · rw [ha] at e
        contradiction
      · have e' := (place_right (e.symm.trans ha)).1
        subst j
        exact ⟨x, y, e, g⟩
    have cover (l) : ∃ y, f l = place p q i y := by
      by_cases h : a = l
      · obtain ⟨x, _, e, _⟩ := mem z hz.symm
        exact ⟨x, h ▸ e⟩
      obtain ⟨_, y, _, e⟩ := mem l h
      exact ⟨y, e⟩
    choose g hg using cover
    apply (hi i).2 b
    refine ⟨g, fun l j h => ?_⟩
    have e := hf l j h
    rw [hg, hg, glue_cell hp hq] at e
    exact e
  · have cover (l) : ∃ y, f l = .inl y := by
      cases he : f l with
      | inl x => exact ⟨_, rfl⟩
      | inr z => exact (h ⟨_, _, _, he⟩).elim
    choose g hg using cover
    apply h₀.2 b
    refine ⟨g, fun l j h => ?_⟩
    have e := hf l j h
    rw [hg, hg, glue_left hp hq] at e
    exact e

private theorem glue_extend (hk : 2 ≤ k) (hp : Ports H p) (hq : ∀ i, Ports G (q i))
    {c : Paint V} (hc : Good k G c)
    (fill : ∀ i, ∃ d, Good k H d ∧ ∀ t, signal p d t = signal (q i) c t) :
    ∃ d, Good k (glue H p hq) d ∧ ∀ x y, G.Adj x y → d (.inl x) (.inl y) = c x y := by
  classical
  choose e he agree using fill
  let R x y := G.Adj x y ∧ c x y = true
  let S i x y := H.Adj x y ∧ e i x y = true
  have eq (i t u) : R (q i t) (q i u) ↔ S i (p t) (p u) := by
    simp only [R, S, (hq i).2, hp.2]
    refine and_congr_right fun h => ?_
    obtain ⟨t, a⟩ := t
    obtain ⟨u, b⟩ := u
    obtain ⟨rfl, ne⟩ : t = u ∧ a ≠ b := h
    cases a <;> cases b <;> try contradiction
    · rw [show e i _ _ = c _ _ from agree i t]
    · rw [(he i).1, hc.1, show e i _ _ = c _ _ from agree i t]
  let d x y := decide (paste p q R S x y)
  have hs : Sym d := by
    have s {x y} : paste p q R S x y → paste p q R S y x := paste_symm
      (fun a b h => ⟨h.1.symm, (hc.1 _ _).trans h.2⟩)
      (fun i a b h => ⟨h.1.symm, ((he i).1 _ _).trans h.2⟩)
    exact fun _ _ => decide_eq_decide.mpr ⟨s, s⟩
  have base (x y) (h : G.Adj x y) : d (.inl x) (.inl y) = c x y := by
    simp [d, paste_left eq, R, h]
  refine ⟨d, glue_good hk hp hq hs ⟨fun _ _ => hs _ _, ?_⟩ ?_, base⟩
  · rintro b ⟨f, hf⟩
    exact hc.2 b ⟨f, fun i j h => ⟨(hf i j h).1, (base _ _ (hf i j h).1).symm.trans
      (hf i j h).2⟩⟩
  · intro i
    refine ⟨fun _ _ => hs _ _, ?_⟩
    rintro b ⟨f, hf⟩
    apply (he i).2 b
    refine ⟨f, fun a l h => ⟨(hf a l h).1, ?_⟩⟩
    simpa [pull, d, paste_cell hq eq, S, (hf a l h).1] using (hf a l h).2

end Glue

/-! ### A fixed graph for the constraint on one input edge -/

-- Two reference bits and a three-bit palette at each endpoint.
private abbrev Label (A : Type) := Bool ⊕ A × Fin 3
private abbrev Test := Option Bool ⊕ Fin 3

-- The first test separates the reference bits. Two tests require nonempty
-- palettes and three more forbid sharing any one color across the edge.
private def slot : Test → Fin 4 → Label Bool
  | .inl none, j => .inl (decide (j ≠ 0))
  | .inl (some x), j => if h : j.val = 0 then .inl false else .inr (x, ⟨j.val-1, by omega⟩)
  | .inr a, j => if j = 1 then .inr (false, a) else if j = 2 then .inr (true, a) else .inl true

private def Accept (z : Label Bool → Bool) := ∀ t b, ¬∀ j, z (slot t j) = b

private theorem accept_iff (z : Label Bool → Bool) : Accept z ↔
    z (.inl false) ≠ z (.inl true) ∧
    (∀ x, ∃ a, z (.inr (x, a)) ≠ z (.inl false)) ∧
    ∀ a, z (.inr (false, a)) = z (.inl true) → z (.inr (true, a)) ≠ z (.inl true) := by
  have four : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  constructor
  · intro h
    refine ⟨fun e => h (.inl none) (z (.inl true)) ?_, ?_, ?_⟩
    · intro j
      rcases four j with rfl | rfl | rfl | rfl <;> first | exact e | rfl
    · intro x
      by_contra! hn
      apply h (.inl (some x)) (z (.inl false))
      intro j
      simp only [slot]
      split <;> first | rfl | exact hn _
    · intro a e f
      apply h (.inr a) (z (.inl true))
      intro j
      rcases four j with rfl | rfl | rfl | rfl <;> first | exact e | exact f | rfl
  · rintro ⟨ne, use, disj⟩ (o | a) b h
    · cases o with
      | none => exact ne ((h 0).trans (h 1).symm)
      | some x =>
        obtain ⟨a, ha⟩ := use x
        have three : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
        rcases three a with rfl | rfl | rfl
        · exact ha ((h 1).trans (h 0).symm)
        · exact ha ((h 2).trans (h 0).symm)
        · exact ha ((h 3).trans (h 0).symm)
    · exact disj a ((h 1).trans (h 0).symm) ((h 2).trans (h 0).symm)

private def group (i j : Fin k) : Fin 4 := ⟨min 3 (i.val + j.val - 1), by omega⟩

private theorem group_onto (hk : 4 ≤ k) (a : Fin 4) :
    ∃ i j : Fin k, i ≠ j ∧ group i j = a := by
  by_cases h : a.val = 3
  · exact ⟨⟨1, by omega⟩, ⟨3, by omega⟩, by simp, Fin.ext (by simp [group, h])⟩
  · exact ⟨⟨0, by omega⟩, ⟨a.val+1, by omega⟩, by simp, Fin.ext (by simp [group]; omega)⟩

private abbrev Core (k : ℕ) := (Label Bool × Bool) ⊕ Test × Fin k

private def core (k : ℕ) : SimpleGraph (Core k) where
  Adj
    | .inl x, .inl y => (wires (Label Bool)).Adj x y
    | .inr x, .inr y => x.1 = y.1 ∧ x.2 ≠ y.2
    | _, _ => False
  symm := ⟨by rintro (x | x) (y | y) <;> simp [wires, eq_comm]⟩
  loopless := ⟨by rintro (x | x) <;> simp [wires]⟩

private def paintCore (z : Label Bool → Bool) : Paint (Core k)
  | .inl x, .inl y => if x.1 = y.1 then z x.1 else false
  | .inr x, .inr y => if x.1 = y.1 then z (slot x.1 (group x.2 y.2)) else false
  | _, _ => false

private theorem core_good (hk : 4 ≤ k) {z : Label Bool → Bool} (h : Accept z) :
    Good k (core k) (paintCore z) := by
  constructor
  · rintro (x | x) (y | y) <;> simp only [paintCore]
    · by_cases e : x.1 = y.1
      · simp [e]
      · simp [e, Ne.symm e]
    · by_cases e : x.1 = y.1
      · simp [e, group, Nat.add_comm]
      · simp [e, Ne.symm e]
  · rintro b ⟨f, hf⟩
    let l : Fin k := ⟨0, by omega⟩
    cases hl : f l with
    | inl x =>
      have left (j) : ∃ y, f j = .inl y := by
        by_cases a : l = j
        · exact ⟨x, a ▸ hl⟩
        have e := (hf l j a).1
        cases hj : f j <;> simp [hl, hj, core] at e ⊢
      choose g hg using left
      exact (free_iff _ _).mp (wires_free _ (by omega : 3 ≤ k))
        ⟨g, fun i j a => by simpa [core, hg] using (hf i j a).1⟩
    | inr x =>
      have right (j) : ∃ y, f j = .inr (x.1, y) := by
        by_cases a : l = j
        · exact ⟨x.2, a ▸ hl⟩
        have e := (hf l j a).1
        cases hj : f j with
        | inl y => simp [hl, hj, core] at e
        | inr y =>
          simp only [hl, hj, core] at e
          exact ⟨y.2, by rw [e.1]⟩
      choose g hg using right
      have inj : Function.Injective g := fun i j e => by_contra fun ne =>
        (hf i j ne).1.ne (by rw [hg, hg, e])
      have onto := (Fintype.bijective_iff_injective_and_card g).mpr ⟨inj, rfl⟩ |>.2
      apply h x.1 b
      intro a
      obtain ⟨i, j, ne, rfl⟩ := group_onto hk a
      obtain ⟨u, rfl⟩ := onto i
      obtain ⟨v, rfl⟩ := onto j
      simpa [hg, paintCore] using (hf u v (fun e => ne (congrArg g e))).2

private abbrev Link (k : ℕ) := Test × {a : Fin k × Fin k // a.1 ≠ a.2}

private def link (l : Link k) : Bool × Bool → Core k
  | (false, b) => .inl (slot l.1 (group l.2.val.1 l.2.val.2), b)
  | (true, b) => .inr (l.1, if b then l.2.val.2 else l.2.val.1)

private theorem links (l : Link k) : Ports (core k) (link l) := by
  have ne := l.2.property
  have inj : Function.Injective (fun b : Bool => if b then l.2.val.2 else l.2.val.1) := by
    rintro (_ | _) (_ | _) <;> simp [ne, ne.symm]
  constructor
  · rintro ⟨_ | _, a⟩ ⟨_ | _, b⟩ <;> simp [link, inj.eq_iff]
  · rintro ⟨_ | _, a⟩ ⟨_ | _, b⟩ <;> simp [link, core, wires, inj.eq_iff]

private def Realizes (k : ℕ) (H : SimpleGraph W) (p : Label Bool × Bool → W) :=
  Ports H p ∧ (∀ c, Good k H c → Accept (signal p c)) ∧
    ∀ z, Accept z → ∃ c, Good k H c ∧ ∀ t, signal p c t = z t

private theorem gadget (hk : 4 ≤ k) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (p : Label Bool × Bool → W),
      Realizes k H p := by
  classical
  obtain ⟨W, inst, H, p, hp, force, fill⟩ := sender_aux hk (k-2) (by omega)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ k)] at force fill
  let includePort : Label Bool × Bool → Core k ⊕ Link k × W := Sum.inl ∘ Sum.inl
  refine ⟨Core k ⊕ Link k × W, inferInstance, glue H p (links (k := k)), includePort,
    ⟨Sum.inl_injective.comp Sum.inl_injective, fun x y => glue_left hp links _ _⟩, ?_, ?_⟩
  · intro d hd t b h
    apply hd.2 b
    refine ⟨fun j => .inl (.inr (t, j)), fun i j ne =>
      ⟨(glue_left hp links _ _).mpr ⟨rfl, ne⟩, ?_⟩⟩
    let l : Link k := (t, ⟨(i, j), ne⟩)
    have gc := restrict (G := H) hd (place p link l) (fun a u => (glue_cell hp links l a u).mpr)
    have eq : signal p (pull (place p link l) d) false = signal p (pull (place p link l) d) true :=
      by_contra fun e => gc.2 false (force _ gc e false)
    simp only [signal, pull, place_port hp] at eq
    exact eq.symm.trans (h (group i j))
  · intro z hz
    have hc := core_good hk hz
    have ext (l : Link k) :
        ∃ d, Good k H d ∧ ∀ t, signal p d t = signal (link l) (paintCore z) t := by
      let b := z (slot l.1 (group l.2.val.1 l.2.val.2))
      obtain ⟨d, hs, h₁, h₂, he⟩ := fill b
      refine ⟨d, ⟨hs, fun a => ?_⟩, fun t => ?_⟩
      · by_cases e : a = b
        · rwa [e]
        · rwa [Bool.eq_not_of_ne e]
      · rw [he]
        cases t <;> simp [signal, link, paintCore, b]
    obtain ⟨d, hd, hd'⟩ := glue_extend (by omega) hp links hc ext
    refine ⟨d, hd, fun t => ?_⟩
    have h := hd' (.inl (t, false)) (.inl (t, true)) ⟨rfl, Bool.false_ne_true⟩
    simpa [signal, includePort, paintCore] using h

/-! ### One copy per edge, with shared reference and vertex signals -/

private abbrev Edge := ℕ × ℕ
private abbrev Pin := Label ℕ × Bool
private abbrev Port := Label Bool × Bool
private abbrev Occ (es : List Edge) := {e // e ∈ es}

private def label (e : Edge) : Label Bool → Label ℕ
  | .inl b => .inl b
  | .inr (x, a) => .inr (if x then e.2 else e.1, a)

private def site (e : Edge) (x : Port) : Pin := (label e x.1, x.2)

private theorem sites {e : Edge} (he : e.1 ≠ e.2) : Ports (wires (Label ℕ)) (site e) := by
  have hi : Function.Injective (label e) := by
    rintro (a | ⟨_ | _, i⟩) (b | ⟨_ | _, j⟩) <;> simp [label, he, he.symm]
  constructor
  · exact fun x y h => Prod.ext (hi (congrArg Prod.fst h)) (congrArg (fun z : Pin => z.2) h)
  · intro x y
    simp [site, wires, hi.eq_iff]

private theorem palettes (es : List Edge) :
    (∃ z : Label ℕ → Bool, ∀ e ∈ es, Accept (z ∘ label e)) ↔ ∃ c, ColProper c es := by
  classical
  constructor
  · rintro ⟨z, h⟩
    let active x a := z (.inr (x, a)) ≠ z (.inl false)
    have pick (x : ℕ) : ∃ a, (∃ b, active x b) → active x a := by
      by_cases h : ∃ b, active x b
      · exact ⟨h.choose, fun _ => h.choose_spec⟩
      · exact ⟨0, fun e => (h e).elim⟩
    choose c hc using pick
    refine ⟨c, fun e he eq => ?_⟩
    obtain ⟨hne, use, disj⟩ := (accept_iff _).mp (h e he)
    have left : active e.1 (c e.1) := hc _ (use false)
    have right : active e.2 (c e.2) := hc _ (use true)
    rw [← eq] at right
    exact disj _ (same_other _ _ _ left.symm hne) (same_other _ _ _ right.symm hne)
  · rintro ⟨c, hc⟩
    let z : Label ℕ → Bool := Sum.elim id fun p => decide (c p.1 = p.2)
    refine ⟨z, fun e he => (accept_iff _).mpr ⟨Bool.false_ne_true, ?_, ?_⟩⟩
    · intro x
      exact ⟨c (if x then e.2 else e.1), by simp [z, label]⟩
    · intro a
      simp only [Function.comp_apply, label, z, Sum.elim_inl, Sum.elim_inr, id_eq,
        Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      exact fun h h' => hc e he (h.trans (of_decide_eq_true h').symm)

-- A sparse numbering: no loop over the (binary) vertex bound is needed.
private def zipNat (a b : ℕ) := (a + b) * (a + b) + b

private theorem zipNat_mono {a b u v : ℕ} (ha : a ≤ u) (hb : b ≤ v) :
    zipNat a b ≤ zipNat u v := Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) hb

private theorem zipNat_inj {a b u v : ℕ} (e : zipNat a b = zipNat u v) : a = u ∧ b = v := by
  have lt {i j x y : ℕ} (h : i+j < x+y) : zipNat i j < zipNat x y := by
    have m := Nat.mul_le_mul h h
    simp only [Nat.succ_mul, Nat.mul_succ] at m
    unfold zipNat
    omega
  have h : a+b = u+v := le_antisymm (le_of_not_gt (fun l => (lt l).ne e.symm))
    (le_of_not_gt (fun l => (lt l).ne e))
  unfold zipNat at e
  rw [h] at e
  omega

private def labelNum : Label ℕ → ℕ
  | .inl a => a.toNat
  | .inr (x, i) => 2 + 3*x + i.val

private def pinNum (x : Pin) := 2 * labelNum x.1 + x.2.toNat

private theorem pinNum_inj : Function.Injective pinNum := by
  have hi : Function.Injective labelNum := by
    rintro ((_ | _) | ⟨x, i⟩) ((_ | _) | ⟨y, j⟩) <;> simp [labelNum] <;> omega
  rintro ⟨a, b⟩ ⟨d, e⟩ h
  cases b <;> cases e <;> simp [pinNum, hi.eq_iff] at h ⊢ <;> omega

variable [Fintype W]

private noncomputable def number (e : I → Edge) : (Pin ⊕ I × W) → ℕ
  | .inl x => 2 * pinNum x
  | .inr (i, w) => 2 * zipNat (zipNat (e i).1 (e i).2) (Fintype.equivFin W w).val + 1

private theorem number_inj {e : I → Edge} (he : Function.Injective e) :
    Function.Injective (number (W := W) e) := by
  rintro (x | ⟨i, x⟩) (y | ⟨j, y⟩) h <;> simp only [number] at h
  · exact congrArg Sum.inl (pinNum_inj (by omega))
  · omega
  · omega
  · obtain ⟨a, b⟩ := zipNat_inj (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (Nat.add_right_cancel h))
    have ij := he (Prod.ext (zipNat_inj a).1 (zipNat_inj a).2)
    have xy := (Fintype.equivFin W).injective (Fin.ext b)
    rw [ij, xy]

private noncomputable def addr (p : Port → W) (e : Edge) (x : W) :=
  number id (place p site e x)

private theorem number_place {es : List Edge} (p : Port → W) (i : Occ es) (w : W) :
    number Subtype.val (place p (fun j : Occ es => site j.val) i w) = addr p i.val w := by
  classical
  unfold addr place
  split <;> rfl

private def ceiling (W : Type) [Fintype W] (n : ℕ) :=
  2 * (4 + 6*n + zipNat (zipNat n n) (Fintype.card W)) + 2

private theorem addr_lt (p : Port → W) {e : Edge} {n : ℕ} (hu : e.1 < n) (hv : e.2 < n)
    (w : W) : addr p e w < ceiling W n := by
  classical
  unfold addr place ceiling
  split
  · rename_i h
    generalize h.choose = t
    rcases t with ⟨b | ⟨x, i⟩, y⟩
    · cases b <;> cases y <;> simp [number, site, label, pinNum, labelNum] <;> omega
    · cases x <;> cases y <;> simp [number, site, label, pinNum, labelNum] <;> omega
  · have h := zipNat_mono (zipNat_mono hu.le hv.le) (Fintype.equivFin W w).isLt.le
    simp only [number, id_eq]
    omega

-- Remove repeated signal edges after orienting all edges by increasing number.
private def insertEdge (s : List Edge) (a : Edge) := if a ∈ s then s else a :: s

private def unique (s : List Edge) := s.foldl insertEdge []

private theorem unique_spec (s : List Edge) :
    (unique s).Nodup ∧ ∀ a, a ∈ unique s ↔ a ∈ s := by
  suffices ∀ r : List Edge, r.Nodup → (s.foldl insertEdge r).Nodup ∧
      ∀ a, a ∈ s.foldl insertEdge r ↔ a ∈ r ∨ a ∈ s by simpa [unique] using this [] (by simp)
  induction s with
  | nil => simp
  | cons x s ih =>
    intro r hr
    rw [List.foldl_cons, insertEdge]
    split
    · rename_i hx
      refine ⟨(ih r hr).1, fun a => ?_⟩
      rw [(ih r hr).2, List.mem_cons]
      grind only
    · rename_i hx
      simpa [or_assoc, or_left_comm, or_comm] using ih (x :: r) (List.nodup_cons.mpr ⟨hx, hr⟩)

private noncomputable def arcs (H : SimpleGraph W) : List (W × W) := by
  classical
  exact (Finset.univ.filter fun x : W × W => H.Adj x.1 x.2).toList

private noncomputable def emit (H : SimpleGraph W) (p : Port → W) (e : Edge) :=
  (arcs H).flatMap fun a =>
    if decide (addr p e a.1 < addr p e a.2) then [(addr p e a.1, addr p e a.2)] else []

private noncomputable def output (H : SimpleGraph W) (p : Port → W)
    (g : GraphColoring.GraphColoringInstance) :
    MonochromaticTriangle.MonochromaticTriangleInstance :=
  (ceiling W g.1, unique (g.2.1.flatMap (emit H p)))

variable {H : SimpleGraph W} {p : Port → W} {es : List Edge} {n : ℕ}

private theorem mem_out {a : Edge} : a ∈ (output H p (n, es, 3)).2 ↔
    ∃ e ∈ es, ∃ x y, H.Adj x y ∧ addr p e x < addr p e y ∧ (addr p e x, addr p e y) = a := by
  classical
  rw [output, (unique_spec _).2]
  simp [emit, arcs, List.mem_ite_nil_right, Prod.exists, eq_comm]

private theorem wf_out (H : SimpleGraph W) (p : Port → W)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    MonochromaticTriangle.WellFormed (output H p (n, es, 3)) := by
  refine ⟨(unique_spec _).1, fun a ha => ?_⟩
  obtain ⟨e, he, x, y, -, lt, rfl⟩ := mem_out.mp ha
  have hy := addr_lt p (hb _ he).1 (hb _ he).2.1 y
  refine ⟨lt.trans hy, hy, lt.ne, fun hr => ?_⟩
  obtain ⟨_, _, _, _, _, lt', h⟩ := mem_out.mp hr
  obtain ⟨a, b⟩ := Prod.mk.inj h
  rw [a, b] at lt'
  exact lt.not_ge lt'.le

private theorem edge_out {a b : Fin (ceiling W n)} :
    (edgeGraph (ceiling W n) (output H p (n, es, 3)).2).Adj a b →
    ∃ e ∈ es, ∃ x y, H.Adj x y ∧ addr p e x = a.val ∧ addr p e y = b.val := by
  rintro ⟨_, h | h⟩
  · obtain ⟨e, he, x, y, hxy, -, h⟩ := mem_out.mp h
    exact ⟨e, he, x, y, hxy, Prod.mk.inj h⟩
  · obtain ⟨e, he, x, y, hxy, -, h⟩ := mem_out.mp h
    exact ⟨e, he, y, x, hxy.symm, (Prod.mk.inj h).symm⟩

private theorem from_output (hr : Realizes k H p)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hf : MonochromaticCliqueFeasible k (output H p (n, es, 3))) : ∃ c, ColProper c es := by
  classical
  obtain ⟨d, hd⟩ := (split_iff _).mp hf
  let q (i : Occ es) := site i.val
  have hq (i) : Ports (wires (Label ℕ)) (q i) := sites (hb _ i.property).2.2
  let D (x y : ℕ) := if hx : x < ceiling W n then
    if hy : y < ceiling W n then d ⟨x, hx⟩ ⟨y, hy⟩ else false else false
  apply (palettes es).mp
  refine ⟨signal (fun t => 2 * pinNum t) D, fun e he => ?_⟩
  let i : Occ es := ⟨e, he⟩
  let f (w) : Fin (ceiling W n) := ⟨addr p e w, addr_lt p (hb e he).1 (hb e he).2.1 w⟩
  have inj : Function.Injective f := by
    intro x y h
    apply place_inj p hq i
    apply number_inj (e := fun j : Occ es => j.val) Subtype.val_injective
    rw [number_place, number_place]
    exact congrArg Fin.val h
  have good : Good k H (pull f d) := by
    apply restrict hd
    intro x y h
    have ne := inj.ne h.ne
    refine ⟨ne, ?_⟩
    rcases lt_or_gt_of_ne (show addr p e x ≠ addr p e y from fun h => ne (Fin.ext h)) with l | l
    · exact .inl (mem_out.mpr ⟨e, he, x, y, h, l, rfl⟩)
    · exact .inr (mem_out.mpr ⟨e, he, y, x, h.symm, l, rfl⟩)
  have eq (x y) : pull f d x y = D (addr p e x) (addr p e y) := by
    simp only [pull, f, D, dite_eq_left (addr_lt p (hb e he).1 (hb e he).2.1 _)]
    rfl
  convert hr.2.1 _ good using 1
  funext t
  simp only [signal, Function.comp_apply, eq, addr, place_port hr.1]
  rfl

private theorem to_output (hk : 4 ≤ k) (hr : Realizes k H p)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (h : ∃ c, ColProper c es) : MonochromaticCliqueFeasible k (output H p (n, es, 3)) := by
  classical
  obtain ⟨z, hz⟩ := (palettes es).mpr h
  let q (i : Occ es) := site i.val
  have hq (i) : Ports (wires (Label ℕ)) (q i) := sites (hb _ i.property).2.2
  let c (x y : Pin) := if x.1 = y.1 then z x.1 else false
  have hc : Good k (wires (Label ℕ)) c := by
    constructor
    · intro x y
      by_cases e : x.1 = y.1
      · simp [c, e]
      · simp [c, e, Ne.symm e]
    · rintro b ⟨f, hf⟩
      exact (free_iff _ _).mp (wires_free _ (by omega : 3 ≤ k)) ⟨f, fun i j ne => (hf i j ne).1⟩
  have fill (i : Occ es) : ∃ d, Good k H d ∧ ∀ t, signal p d t = signal (q i) c t := by
    obtain ⟨d, hd, he⟩ := hr.2.2 _ (hz i.val i.property)
    exact ⟨d, hd, fun t => by rw [he]; simp [signal, q, c, site]⟩
  obtain ⟨d, hd, -⟩ := glue_extend (by omega) hr.1 hq hc fill
  let num := number (W := W) (fun i : Occ es => i.val)
  let back (x : Fin (ceiling W n)) := Function.invFun num x.val
  apply (split_iff _).mpr
  refine ⟨pull back d, restrict hd back ?_⟩
  intro a b hab
  obtain ⟨e, he, x, y, hxy, hx, hy⟩ := edge_out (n := n) (es := es) (H := H) (p := p) hab
  let i : Occ es := ⟨e, he⟩
  have ret (a : Fin (ceiling W n)) (x : W) (ha : addr p e x = a.val) :
      back a = place p q i x := by
    have hinj : Function.Injective num := number_inj Subtype.val_injective
    unfold back
    rw [← ha, ← number_place p i x]
    exact Function.leftInverse_invFun hinj _
  rw [ret _ _ hx, ret _ _ hy, glue_cell hr.1 hq]
  exact hxy

/-! ### Polynomial-time encoding and composition -/

open PolyRaw (pair fst snd snd_fst snd_snd const natAdd natMul singleton listFlatMap)

private theorem poly_insert : PolyRaw (fun q : List Edge × Edge => insertEdge q.1 q.2) := by
  let test (q : List Edge × Edge) (x : Edge) :=
    if decide (q.2.1 = x.1) && decide (q.2.2 = x.2) then [true] else []
  have check : PolyRaw (fun q : List Edge × Edge => q.1.flatMap (test q)) := by
    refine listFlatMap (f := test) fst ?_
    exact PolyRaw.ite (PolyRaw.boolOp Bool.and
      ((pair (fst.comp snd_fst) snd_fst).comp PolyRaw.natEq)
      ((pair (fst.comp snd_snd) snd_snd).comp PolyRaw.natEq)) (const [true]) PolyRaw.nil
  have pred := (pair (const 0) (check.comp PolyRaw.length)).comp PolyRaw.natLt
  refine (PolyRaw.ite pred fst (PolyRaw.cons snd fst)).congr fun q => ?_
  have iff : 0 < (q.1.flatMap (test q)).length ↔ q.2 ∈ q.1 := by
    rw [List.length_pos_iff_exists_mem]
    simp [test, List.mem_ite_nil_right]
  simp only [insertEdge, decide_eq_true_eq, iff]

private theorem poly_unique : PolyRaw unique := by
  have bound (c l : List Edge) : (bitEncode (l.foldl insertEdge c)).length ≤
      (bitEncode c).length + (bitEncode l).length := by
    induction l generalizing c with
    | nil => simp [PolyRaw.encode_nil]
    | cons a l ih =>
      rw [List.foldl_cons, PolyRaw.encode_cons, List.length_append]
      apply (ih _).trans
      unfold insertEdge
      split
      · omega
      · rw [PolyRaw.encode_cons, List.length_append]
        omega
  have hf := PolyRaw.foldl poly_insert Polynomial.X (fun c l => by
    rw [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit]
    exact (bound c l).trans (by omega))
  exact (pair PolyRaw.nil PolyRaw.id).comp hf

private theorem poly_zip {A : Type} [BitstringEncoding A] {f g : A → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => zipNat (f a) (g a) :=
  natAdd (natMul (natAdd hf hg) (natAdd hf hg)) hg

-- The port test, the index of an internal vertex and the list of arcs are
-- constants of the reduction, not computations on the input graph.
private theorem poly_addr (p : Port → W) (w : W) : PolyRaw fun e => addr p e w := by
  classical
  by_cases h : ∃ t, p t = w
  · simp only [addr, place, dite_eq_left h, number]
    generalize h.choose = t
    rcases t with ⟨b | ⟨x, i⟩, y⟩
    · exact const (2 * (2 * b.toNat + y.toNat))
    · cases x
      · exact natMul (const 2) (natAdd (natMul (const 2)
          (natAdd (natAdd (const 2) (natMul (const 3) fst)) (const i.val))) (const y.toNat))
      · exact natMul (const 2) (natAdd (natMul (const 2)
          (natAdd (natAdd (const 2) (natMul (const 3) snd)) (const i.val))) (const y.toNat))
  · simp only [addr, place, dite_eq_right h, number, id_eq]
    exact natAdd (natMul (const 2) (poly_zip (poly_zip fst snd) (const _))) (const 1)

private theorem poly_emit (H : SimpleGraph W) (p : Port → W) : PolyRaw (emit H p) := by
  unfold emit
  induction arcs H with
  | nil => exact PolyRaw.nil
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    have h := pair (poly_addr p x.1) (poly_addr p x.2)
    exact (PolyRaw.ite (h.comp PolyRaw.natLt) (singleton h) PolyRaw.nil).append ih

private theorem poly_output (H : SimpleGraph W) (p : Port → W) : PolyRaw (output H p) := by
  have bound : PolyRaw (ceiling W) :=
    natAdd (natMul (const 2) (natAdd (natAdd (const 4) (natMul (const 6) PolyRaw.id))
      (poly_zip (poly_zip PolyRaw.id PolyRaw.id) (const _)))) (const 2)
  exact pair (fst.comp bound) ((listFlatMap (f := fun _ => emit H p) snd_fst
    (snd.comp (poly_emit H p))).comp poly_unique)

open GraphColoring.Hardness GraphColoring.Transducer

private theorem output_correct (hk : 4 ≤ k) (hr : Realizes k H p)
    (hw : GraphColoring.WellFormed (n, es, 3)) :
    GraphColoring.graphColoringDec (bitEncode ((n, es, 3) : GraphColoring.GraphColoringInstance)) =
      monochromaticCliqueFixedKDec k (bitEncode (output H p (n, es, 3))) := by
  have hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩
  rw [Bool.eq_iff_iff]
  simp only [GraphColoring.graphColoringDec, monochromaticCliqueFixedKDec,
    bitDecode_bitEncode, decide_eq_true_eq, hw, wf_out H p hb, true_and]
  change (edgeGraph n es).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper hb]
  exact ⟨to_output hk hr hb, from_output hr hb⟩

/-- **SAT reduces to MONOCHROMATIC K_k for every fixed `k ≥ 4`.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT6], comment (Burr, 1976); Burr
(1990). -/
public theorem satDec_polyManyOneRed_monochromaticCliqueFixedK (k : ℕ) (_hk : 4 ≤ k) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (monochromaticCliqueFixedKDec k) := by
  obtain ⟨W, inst, H, p, hr⟩ := gadget _hk
  obtain ⟨F, hF, spec⟩ := poly_output H p
  refine ⟨F ∘ convF ∘ reduceCol, (isPolyTime_reduceCol.comp isPolyTime_convF).comp hF, ?_⟩
  intro x
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hw := wellFormed_target (n := n) (es := es) fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx, convF_encodeE,
    spec, ← graphColoringDec_target hb]
  exact output_correct _hk hr hw

end MetaMathlibExt.Complexity.NPComplete.MonochromaticCliqueFixedK
