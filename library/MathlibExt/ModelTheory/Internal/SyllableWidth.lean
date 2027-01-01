/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.Internal.FreeProductSyllables
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Group

/-! # Reduced one-variable words with coefficients of bounded syllable width -/

@[expose] public section

namespace Palette.Internal
open Merz

/-- The infinite cyclic group in which the exponents of syllables take their values. -/
abbrev C := FreeGroup Unit

/-- The free group of rank `r`. -/
abbrev F (r : ℕ) := FreeGroup (Fin r)

variable {r : ℕ}

/-- A syllable: a generator together with an exponent. -/
abbrev Letter (r : ℕ) := Σ _ : Fin r, C

/-- Lists of syllables. -/
abbrev Word (r : ℕ) := List (Letter r)

/-- The reduced list of syllables of an element of `F r`. -/
noncomputable def word (x : F r) : Word r := syl (freeGroupEquivCoprodI x)

/-- The power of the generator `i` with exponent `a`. -/
def atom (i : Fin r) (a : C) : F r := FreeGroup.of i ^ (ex a).toAdd

/-- The product of a list of syllables. -/
def eval (l : Word r) := pr atom l

/-- The number of different exponents in a list of syllables. -/
noncomputable def width (l : Word r) := (l.map Sigma.snd).toFinset.card

/-- The width of an element of `F r`: the number of different exponents of its syllables. -/
noncomputable def size (x : F r) := width (word x)

/-- The inverse of a syllable. -/
def flip (p : Letter r) : Letter r := ⟨p.1, p.2⁻¹⟩

/-- The inverses of the syllables of a list, in reverse order. -/
def rev (l : Word r) : Word r := l.reverse.map flip

lemma val_word (x : F r) : Val (word x) := syl_val _
@[simp] lemma eval_word (x : F r) : eval (word x) = x := syl_prod x
@[simp] lemma eval_append (l k : Word r) : eval (l ++ k) = eval l * eval k := pr_append _ _ _
lemma word_eval {l : Word r} (h : Val l) : word (eval l) = l := syl_eq h (equiv_pr l).symm

lemma val_left {l k : Word r} (h : Val (l ++ k)) : Val l :=
  ⟨fun p hp => h.1 p (List.mem_append_left _ hp), (List.isChain_append.mp h.2).1⟩
lemma val_right {l k : Word r} (h : Val (l ++ k)) : Val k :=
  ⟨fun p hp => h.1 p (List.mem_append_right _ hp), (List.isChain_append.mp h.2).2.1⟩
lemma width_le {l k : Word r} (h : ∀ p ∈ l, p ∈ k) : width l ≤ width k := by
  apply Finset.card_le_card
  intro t ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, h p hp, rfl⟩)
private lemma width_append (l k : Word r) : width (l ++ k) ≤ width l + width k := by
  unfold width
  rw [List.map_append, List.toFinset_append]; exact Finset.card_union_le _ _
private lemma width_rev (l : Word r) : width (rev l) = width l := by
  have e : ((rev l).map Sigma.snd).toFinset = (l.map Sigma.snd).toFinset.image Inv.inv := by
    ext x
    simp [rev, flip, Function.comp_def]
    grind
  unfold width
  rw [e, Finset.card_image_of_injective _ inv_injective]
private lemma val_rev {l : Word r} (h : Val l) : Val (rev l) := by
  constructor
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact inv_ne_one.mpr (h.1 _ (List.mem_reverse.mp hq))
  · rw [rev, List.isChain_map, List.isChain_reverse]
    exact h.2.imp fun _ _ e => Ne.symm e
lemma word_inv (x : F r) : word x⁻¹ = rev (word x) := by
  have e : ∀ l : Word r, eval (rev l) = (eval l)⁻¹ := by
    intro l
    induction l with
    | nil => simp [rev, eval, pr]
    | cons p t ih =>
      rw [show rev (p :: t) = rev t ++ [flip p] by simp [rev], eval_append, ih]
      simp [flip, eval, pr, atom]
  rw [← word_eval (val_rev (val_word x)), e, eval_word]
@[simp] lemma size_inv (x : F r) : size x⁻¹ = size x := by
  unfold size; rw [word_inv, width_rev]
@[simp] lemma word_one : word (1 : F r) = [] := by
  exact word_eval (l := ([] : Word r)) ⟨by simp, List.isChain_nil⟩

-- Only the prefix near the join is changed; no bound on its length is needed.
private lemma joint_form (l k : Word r) (hl : Val l) (hk : Val k) :
    ∃ p q z : Word r, k = p ++ z ∧ word (eval l * eval k) = q ++ z ∧
      (∃ a : C, ∀ t ∈ p, t.2 = a ∨ flip t ∈ l) ∧
      width q ≤ width l + 1 ∧ q.length ≤ l.length + p.length ∧
      (q.length = l.length + p.length → q = l ++ p) := by
  induction l using List.reverseRecOn generalizing k with
  | nil =>
    refine ⟨[], [], k, rfl, ?_, ⟨1, by simp⟩, by simp, by simp, by simp⟩
    rw [show eval ([] : Word r) = 1 from rfl, one_mul, word_eval hk]; rfl
  | append_singleton l p ih =>
    have hl' := val_left hl
    have hw : width l ≤ width (l ++ [p]) := width_le fun t ht => List.mem_append_left _ ht
    cases k with
    | nil =>
      refine ⟨[], l ++ [p], [], rfl, ?_, ⟨1, by simp⟩, by simp, by simp, by simp⟩
      rw [show eval ([] : Word r) = 1 from rfl, mul_one, word_eval hl, List.append_nil]
    | cons q k =>
      have hk' : Val k := ⟨fun t ht => hk.1 _ (List.mem_cons_of_mem _ ht), hk.2.tail⟩
      by_cases hp : p.1 = q.1
      · obtain ⟨i, a⟩ := p
        obtain ⟨j, b⟩ := q
        obtain rfl : i = j := hp
        have e : eval (l ++ [⟨i,a⟩]) * eval (⟨i,b⟩ :: k) =
            eval l * (atom i (a*b) * eval k) := by
          simp [eval, pr, atom, zpow_add, mul_assoc]
        rw [e]
        by_cases hab : a*b = 1
        · have u : b = a⁻¹ := (inv_eq_of_mul_eq_one_right hab).symm
          rw [hab, show atom i 1 = 1 by simp [atom], one_mul]
          obtain ⟨P, Q, Z, rfl, he, ⟨d, hd⟩, hq, hlq, _⟩ := ih k hl' hk'
          refine ⟨⟨i,b⟩ :: P, Q, Z, rfl, he, ⟨d, ?_⟩, by omega, ?_, ?_⟩
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht
            · exact Or.inr (by simp [flip, u])
            exact (hd t ht).imp_right (List.mem_append_left _)
          · simp; omega
          · simp; omega
        · have hv : Val (l ++ ⟨i,a*b⟩ :: k) := by
            constructor
            · intro p' hp'
              simp only [List.mem_append, List.mem_cons] at hp'
              rcases hp' with h | rfl | h
              · exact hl'.1 _ h
              · exact hab
              · exact hk'.1 _ h
            · apply List.isChain_append.mpr
              refine ⟨hl'.2, List.isChain_cons.mpr ⟨(List.isChain_cons.mp hk.2).1, hk'.2⟩, ?_⟩
              intro t ht t' ht'
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ht'
              subst t'
              exact (List.isChain_append.mp hl.2).2.2 _ ht ⟨i,a⟩ (by simp)
          refine ⟨[⟨i,b⟩], l ++ [⟨i,a*b⟩], k, rfl, ?_, ⟨b, by simp⟩, ?_, by simp, by simp⟩
          · rw [List.append_assoc]
            have hcons : eval (⟨i,a*b⟩ :: k) = atom i (a*b) * eval k := by simp [eval, pr]
            simpa only [eval_append, List.singleton_append, hcons] using word_eval hv
          · have e' := width_append l [⟨i,a*b⟩]
            have : width ([⟨i,a*b⟩] : Word r) = 1 := by simp [width]
            omega
      · have hv : Val ((l ++ [p]) ++ q :: k) := by
          constructor
          · intro t ht
            exact (List.mem_append.mp ht).elim (hl.1 _) (hk.1 _)
          · refine List.isChain_append.mpr ⟨hl.2, hk.2, ?_⟩
            simpa using hp
        refine ⟨[], l ++ [p], q :: k, rfl, ?_, ⟨1, by simp⟩, by simp, by simp, by simp⟩
        rw [← eval_append, word_eval hv]
private lemma joint_aux (l k : Word r) (hl : Val l) (hk : Val k) :
    ∃ p q z : Word r, k = p ++ z ∧ word (eval l * eval k) = q ++ z ∧
      width p ≤ width l + 1 ∧ width q ≤ width l + 1 ∧
      q.length ≤ l.length + p.length ∧ (q.length = l.length + p.length → q = l ++ p) := by
  obtain ⟨p,q,z,e,f,⟨a,ha⟩,rest⟩ := joint_form l k hl hk
  refine ⟨p,q,z,e,f,?_,rest⟩
  rw [← width_rev p]
  have hs : ((rev p).map Sigma.snd).toFinset ⊆ insert a⁻¹ (l.map Sigma.snd).toFinset := by
    intro c hc
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    obtain ⟨t',ht',rfl⟩ := List.mem_map.mp ht
    rcases ha t' (List.mem_reverse.mp ht') with he | he
    · exact Finset.mem_insert.mpr (Or.inl (congrArg Inv.inv he))
    exact Finset.mem_insert.mpr (Or.inr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,he,rfl⟩)))
  exact (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
private lemma joint (x y : F r) :
    ∃ p q z : Word r, word y = p ++ z ∧ word (x * y) = q ++ z ∧
      width p ≤ size x + 1 ∧ width q ≤ size x + 1 ∧
      q.length ≤ (word x).length + p.length ∧
      (q.length = (word x).length + p.length → q = word x ++ p) := by
  simpa only [eval_word, size] using joint_aux _ _ (val_word x) (val_word y)
lemma size_mul (x y : F r) : size (x*y) ≤ size x + size y + 1 := by
  obtain ⟨p,q,z,h,k,_,hq,_⟩ := joint x y
  have hz : width z ≤ size y := by
    unfold size; rw [h]; exact width_le fun _ hx => List.mem_append_right _ hx
  rw [size,k]; have := width_append q z; omega
private lemma no_extend {x y : F r} (hx : x ≠ 1) (hy : size x + 1 < size y) :
    ¬ word y <+: word (x*y) := by
  rintro ⟨h,he⟩
  obtain ⟨p,q,z,hp,hq,_,hw,_⟩ := joint x y
  have exists_bad : ∃ t ∈ word y, t ∉ q := by
    by_contra! hf
    exact (not_lt_of_ge ((width_le hf).trans hw)) hy
  obtain ⟨t,ht,hnot⟩ := exists_bad
  have eq := congrArg (List.idxOf t) (he.trans hq)
  rw [List.idxOf_append_of_mem ht,List.idxOf_append_of_notMem hnot] at eq
  have hidx := (show z <:+ word y from ⟨p, hp.symm⟩).idxOf_add_length_le t
  have len := congrArg List.length (he.trans hq)
  rw [List.length_append,List.length_append] at len
  have emp : h = [] := List.length_eq_zero_iff.mp (by omega)
  have e : y = x*y := by
    simpa [emp] using congrArg eval he
  exact hx (mul_right_cancel (e.symm.trans (one_mul y).symm))

/-- The first syllable of `x` is a power of the generator `i`. -/
def Starts (x : F r) (i : Fin r) : Prop := ∃ a ∈ (word x).head?, a.1 = i

lemma starts_of_ne {x : F r} (h : x ≠ 1) : ∃ i, Starts x i := by
  cases e : word x with
  | nil => exact False.elim (h (by rw [← eval_word x,e]; rfl))
  | cons a l => exact ⟨a.1,a,by simp [e],rfl⟩
lemma Starts.ne {x : F r} {i} (h : Starts x i) : x ≠ 1 := by
  rintro rfl; simp [Starts] at h
lemma Starts.unique {x : F r} {i j} (h : Starts x i) (h' : Starts x j) : i = j := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := h'
  exact congrArg Sigma.fst (Option.some.inj (ha.symm.trans hb))
lemma ends_iff (x : F r) (i) : Starts x⁻¹ i ↔ ∃ a ∈ (word x).getLast?, a.1 = i := by
  unfold Starts
  rw [word_inv,rev,List.head?_map,List.head?_reverse]
  cases (word x).getLast? <;> simp [flip]
lemma join {x y : F r} {i j} (h : Starts x⁻¹ i) (k : Starts y j) (hne : i ≠ j) :
    word (x*y) = word x ++ word y := by
  have hv : Val (word x ++ word y) := by
    constructor
    · intro t ht
      exact (List.mem_append.mp ht).elim ((val_word x).1 _) ((val_word y).1 _)
    · refine List.isChain_append.mpr ⟨(val_word x).2,(val_word y).2,?_⟩
      intro a ha b hb
      have he := h.unique ((ends_iff _ _).mpr ⟨a,ha,rfl⟩)
      have he' := k.unique ⟨b,hb,rfl⟩
      exact he ▸ he' ▸ hne
  simpa only [eval_append, eval_word] using word_eval hv
lemma Starts.mul {x y : F r} {a i j} (hx : Starts x a) (h : Starts x⁻¹ i)
    (k : Starts y j) (hne : i ≠ j) : Starts (x*y) a := by
  obtain ⟨t,ht,rfl⟩ := hx
  exact ⟨t,by rw [join h k hne, List.head?_append,show (word x).head? = some t from ht]; rfl,rfl⟩
lemma ends_mul {x y : F r} {i} (h : Starts y⁻¹ i) (hy : size x + 1 < size y) :
    Starts (x*y)⁻¹ i := by
  obtain ⟨p,q,z,hp,hq,hw,_⟩ := joint x y
  have hz : z ≠ [] := by
    intro e
    unfold size at hy
    rw [hp,e,List.append_nil] at hy
    exact (not_le.mpr hy) hw
  rw [ends_iff, hq, List.getLast?_append_of_ne_nil _ hz]
  rwa [ends_iff,hp,List.getLast?_append_of_ne_nil _ hz] at h
lemma starts_conj {c x : F r} {i} (h : Starts x⁻¹ i) (hc : c ≠ 1) (hs : size c + 1 < size x) :
    Starts (x⁻¹*c*x) i := by
  have e : x * (x⁻¹ * c * x) = c * x := by group
  have hn : x⁻¹*c*x ≠ 1 := by
    intro he; rw [he,mul_one] at e; exact hc (mul_right_cancel (e.symm.trans (one_mul x).symm))
  obtain ⟨j,hj⟩ := starts_of_ne hn
  by_cases he : i = j
  · exact he.symm ▸ hj
  · exact False.elim (no_extend hc hs ⟨_, (join h hj he).symm.trans (congrArg word e)⟩)
lemma starts_power {g : F r} {i} (h : Starts g i) (n : ℕ) : Starts (g^(n+1)) i := by
  obtain ⟨j,hj⟩ := starts_of_ne (inv_ne_one.mpr h.ne)
  by_cases hij : j = i
  · subst j
    let v := g^(n+1)
    have hv : v ≠ 1 := by
      intro e; exact h.ne (pow_left_injective (Nat.succ_ne_zero n) (e.trans (one_pow _).symm))
    obtain ⟨k,hk⟩ := starts_of_ne hv
    by_cases e : i = k
    · exact e.symm ▸ hk
    have comm : v*g = g*v := (Commute.refl g).pow_left _
    obtain ⟨p,q,z,hp,hq,_,_,_,hfull⟩ := joint v g
    rw [comm,join hj hk e] at hq
    have len := congrArg List.length hq
    rw [hp] at len
    simp only [List.length_append] at len
    have he : word g ++ word v = word v ++ word g := by
      simpa only [← hp, List.append_assoc] using (hq.trans (congrArg (· ++ z) (hfull (by omega))))
    obtain ⟨a,ha,rfl⟩ := h
    obtain ⟨b,hb,rfl⟩ := hk
    have he' := congrArg List.head? he
    simp only [List.head?_append,show (word g).head? = some a from ha,
      show (word v).head? = some b from hb] at he'
    exact False.elim (e (congrArg Sigma.fst (Option.some.inj he')))
  · induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ']; exact h.mul hj ih hij
lemma split_large {x : F r} {m : ℕ} (hs : 2 * m + 1 < size x) :
    ∃ (A B : F r) (i j : Fin r), x = A * B⁻¹ ∧ Starts A⁻¹ i ∧ Starts B⁻¹ j ∧
      i ≠ j ∧ m < size A ∧ m < size B := by
  have cut : ∀ l : Word r, m < width l → ∃ p q : Word r, l = p ++ q ∧ width p = m+1 := by
    intro l h
    induction l using List.reverseRecOn with
    | nil => simp [width] at h
    | append_singleton l a ih =>
      by_cases h' : m < width l
      · obtain ⟨p,q,e,hw⟩ := ih h'
        exact ⟨p,q ++ [a],by simp [e],hw⟩
      · have k := width_append l [a]
        have u : width [a] = 1 := by simp [width]
        exact ⟨_, [], (List.append_nil _).symm, by omega⟩
  unfold size at hs
  obtain ⟨p,q,hpq,hp⟩ := cut (word x) (by omega)
  rw [hpq] at hs
  have hq : m < width q := by have := width_append p q; omega
  have v := val_word x
  rw [hpq] at v
  have ep := word_eval (val_left v)
  have eq := word_eval (val_right v)
  have pn : p ≠ [] := by intro e; simp [e,width] at hp
  have qn : q ≠ [] := by intro e; simp [e,width] at hq
  let a := p.getLast pn
  let b := q.head qn
  have ha : a ∈ p.getLast? := List.getLast?_eq_some_getLast pn
  have hb : b ∈ q.head? := List.head?_eq_some_head qn
  refine ⟨eval p,(eval q)⁻¹,a.1,b.1,?_,?_,?_,(List.isChain_append.mp v.2).2.2 _ ha _ hb,?_,?_⟩
  · rw [inv_inv, ← eval_append, ← hpq,eval_word]
  · rw [ends_iff,ep]; exact ⟨a,ha,rfl⟩
  · rw [inv_inv,Starts,eq]; exact ⟨b,hb,rfl⟩
  · rw [size,ep,hp]; omega
  · rwa [size_inv,size,eq]

end Palette.Internal
