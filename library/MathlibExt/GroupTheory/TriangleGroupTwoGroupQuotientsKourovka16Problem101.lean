/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.PresentedGroup

/-!
# Infinite `2`-group quotients of the `(2, 4, 8)` triangle group

Let `Γ` be the group with generators `x` and `y` and defining relations `x² = 1`, `y⁴ = 1` and
`(xy)⁸ = 1`. This module proves that `Γ` has an uncountable family of pairwise non-isomorphic
quotients each of which is an infinite `2`-group, which answers a question of J. Wiegold (Kourovka
Notebook, Problem 16.101) affirmatively.

The group is `PresentedGroup` on two generators, indexed by `Fin 2`. A `2`-group, finite or not, is
a group in which the order of every element is a power of two (`IsPGroup 2`). The quotients are
given by an uncountable family of normal subgroups, different members of which have non-isomorphic
quotients.

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
UM-00701292 (`KOU-16.101`)), CC BY 4.0.

## References

* E. I. Khukhro and V. D. Mazurov (eds.), *Unsolved Problems in Group Theory: The Kourovka
  Notebook*, 21st issue (2026), Archive of Solved Problems, Problem 16.101 (J. Wiegold)
  (not read; unverified).
* L. Bartholdi, R. I. Grigorchuk and Z. Šunić, *Branch groups*, arXiv:math/0510294v2, §2.1.1 and
  §2.2.1 (Grigorchuk's groups of automorphisms of the binary tree attached to sequences on three
  symbols) (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.TriangleGroupTwoGroupQuotientsKourovka16Problem101Wanted

/-- **The (2, 4, 8) triangle group.** The group with generators $x$ and $y$ and defining relations
$x^2 = 1$, $y^4 = 1$ and $(xy)^8 = 1$. -/
abbrev wiegoldGroup : Type :=
  PresentedGroup ({FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 4, (FreeGroup.of 0 * FreeGroup.of 1) ^ 8} :
    Set (FreeGroup (Fin 2)))

/-- **Wiegold's question on 2-group quotients of the (2, 4, 8) triangle group (Kourovka 16.101).**
Let $\Gamma$ be the group with generators $x$ and $y$ and defining relations $x^2 = 1$, $y^4 = 1$
and $(xy)^8 = 1$. The assertion is that $\Gamma$ has a family of normal subgroups $N_i$, indexed by
an uncountable set $I$, with two properties. First, for each $i \in I$ the group $\Gamma / N_i$ is
infinite and all its elements have order a power of $2$. Second, for distinct $i, j \in I$ the
groups $\Gamma / N_i$ and $\Gamma / N_j$ are not isomorphic. -/
def uncountablyManyInfiniteTwoGroupQuotients : Prop :=
  ∃ (ι : Type) (_ : Uncountable ι) (N : ι → Subgroup wiegoldGroup) (_ : ∀ i, (N i).Normal),
    (∀ i, Infinite (wiegoldGroup ⧸ N i) ∧ IsPGroup 2 (wiegoldGroup ⧸ N i)) ∧
      ∀ i j, Nonempty ((wiegoldGroup ⧸ N i) ≃* (wiegoldGroup ⧸ N j)) → i = j

open scoped commutatorElement

/-! ### Automorphisms of the binary tree -/

/-- The permutations of the vertices of the binary tree, which are the finite words over `Bool`. -/
private abbrev P := Equiv.Perm (List Bool)

private def swapFun : List Bool → List Bool
  | [] => []
  | x :: w => (!x) :: w

/-- The permutation exchanging the two halves of the tree, below `false` and below `true`. -/
private def swap : P :=
  Function.Involutive.toPerm swapFun (by rintro (_ | ⟨x, w⟩) <;> simp [swapFun])

@[simp] private theorem swap_nil : swap [] = [] := rfl

@[simp] private theorem swap_cons (x : Bool) (w : List Bool) : swap (x :: w) = (!x) :: w := rfl

@[simp] private theorem swap_mul_self : swap * swap = 1 := by
  ext1 w
  cases w <;> simp

@[simp] private theorem swap_inv : swap⁻¹ = swap := inv_eq_of_mul_eq_one_left swap_mul_self

private def halvesFun (p q : P) : List Bool → List Bool
  | [] => []
  | false :: w => false :: p w
  | true :: w => true :: q w

/-- The permutation acting on the two halves of the tree by the two given permutations. -/
private def halves : P × P →* P where
  toFun p :=
    { toFun := halvesFun p.1 p.2
      invFun := halvesFun p.1⁻¹ p.2⁻¹
      left_inv := by rintro (_ | ⟨_ | _, w⟩) <;> simp [halvesFun]
      right_inv := by rintro (_ | ⟨_ | _, w⟩) <;> simp [halvesFun] }
  map_one' := by
    ext1 w
    rcases w with _ | ⟨_ | _, w⟩ <;> simp [halvesFun]
  map_mul' p q := by
    ext1 w
    rcases w with _ | ⟨_ | _, w⟩ <;> simp [halvesFun]

@[simp] private theorem halves_nil (p : P × P) : halves p [] = [] := rfl

@[simp] private theorem halves_false (p : P × P) (w : List Bool) :
    halves p (false :: w) = false :: p.1 w := rfl

@[simp] private theorem halves_true (p : P × P) (w : List Bool) :
    halves p (true :: w) = true :: p.2 w := rfl

@[simp] private theorem halves_one : halves (1, 1) = 1 := map_one halves

private theorem halves_injective : Function.Injective halves := by
  intro p q h
  apply Prod.ext
  · ext1 w
    simpa using Equiv.congr_fun h (false :: w)
  · ext1 w
    simpa using Equiv.congr_fun h (true :: w)

private theorem swap_mul_halves (p q : P) : swap * halves (p, q) = halves (q, p) * swap := by
  ext1 w
  rcases w with _ | ⟨_ | _, w⟩ <;> simp

@[simp] private theorem swap_mul_halves_mul_swap (p q : P) :
    swap * (halves (p, q) * swap) = halves (q, p) := by
  rw [← mul_assoc, swap_mul_halves, mul_assoc, swap_mul_self, mul_one]

/-- The permutation `swap` for `true` and the identity for `false`. -/
private def rootPerm (e : Bool) : P := if e then swap else 1

@[simp] private theorem rootPerm_true : rootPerm true = swap := rfl

@[simp] private theorem rootPerm_false : rootPerm false = 1 := rfl

@[simp] private theorem rootPerm_nil (e : Bool) : rootPerm e [] = [] := by
  cases e <;> simp

@[simp] private theorem rootPerm_inv (e : Bool) : (rootPerm e)⁻¹ = rootPerm e := by
  cases e <;> simp

private theorem rootPerm_xor (d e : Bool) : rootPerm (xor d e) = rootPerm d * rootPerm e := by
  cases d <;> cases e <;> simp

/-! ### Directed automorphisms -/

/-- The elements of the Klein four-group. -/
private abbrev Letter := Bool × Bool

/-- The product in the Klein four-group. -/
private def add (u v : Letter) : Letter := (xor u.1 v.1, xor u.2 v.2)

private theorem add_self (u : Letter) : add u u = (false, false) := by simp [add]

/-- The three nontrivial characters of the Klein four-group, with `true` for the value `-1`. -/
private def chi (i : Fin 3) (u : Letter) : Bool :=
  if i = 0 then u.1 else if i = 1 then u.2 else xor u.1 u.2

private theorem chi_add (i : Fin 3) (u v : Letter) : chi i (add u v) = xor (chi i u) (chi i v) := by
  decide +revert

private theorem exists_chi_eq_false (u : Letter) : ∃ i, chi i u = false := by decide +revert

private theorem exists_chi_eq_true {u : Letter} (hu : u ≠ (false, false)) :
    ∃ i, chi i u = true := by decide +revert

/-- The nontrivial element of the kernel of a character. -/
private def kerLetter (i : Fin 3) : Letter :=
  if i = 0 then (false, true) else if i = 1 then (true, false) else (true, true)

private theorem kerLetter_ne (i : Fin 3) : kerLetter i ≠ (false, false) := by decide +revert

private theorem chi_kerLetter_iff {i j : Fin 3} : chi i (kerLetter j) = false ↔ i = j := by
  decide +revert

/-- The sequence without its first term. -/
private def shift (ω : ℕ → Fin 3) (n : ℕ) : Fin 3 := ω (n + 1)

private def directedFun (u : Letter) : (ℕ → Fin 3) → List Bool → List Bool
  | _, [] => []
  | ω, false :: w => false :: rootPerm (chi (ω 0) u) w
  | ω, true :: w => true :: directedFun u (shift ω) w

private theorem directedFun_add (u v : Letter) (ω : ℕ → Fin 3) (w : List Bool) :
    directedFun (add u v) ω w = directedFun u ω (directedFun v ω w) := by
  induction w generalizing ω with
  | nil => rfl
  | cons x w ih => cases x <;> simp [directedFun, chi_add, rootPerm_xor, ih]

private theorem directedFun_zero (ω : ℕ → Fin 3) (w : List Bool) :
    directedFun (false, false) ω w = w := by
  induction w generalizing ω with
  | nil => rfl
  | cons x w ih => cases x <;> simp [directedFun, chi, ih]

/-- The directed automorphism of an element `u` of the Klein four-group for a sequence of
characters. On the half of the tree below `false` it is the identity if `u` is in the kernel of the
first character, and `swap` otherwise; on the half below `true` it is the directed automorphism of
`u` for the shifted sequence. -/
private def directed (ω : ℕ → Fin 3) (u : Letter) : P :=
  Function.Involutive.toPerm (directedFun u ω) fun w => by
    rw [← directedFun_add, add_self, directedFun_zero]

private theorem directed_eq (ω : ℕ → Fin 3) (u : Letter) :
    directed ω u = halves (rootPerm (chi (ω 0) u), directed (shift ω) u) := by
  ext1 w
  rcases w with _ | ⟨_ | _, w⟩ <;> rfl

private theorem directed_add (ω : ℕ → Fin 3) (u v : Letter) :
    directed ω (add u v) = directed ω u * directed ω v :=
  Equiv.ext (directedFun_add u v ω)

@[simp] private theorem directed_zero (ω : ℕ → Fin 3) : directed ω (false, false) = 1 :=
  Equiv.ext (directedFun_zero ω)

@[simp] private theorem directed_mul_self (ω : ℕ → Fin 3) (u : Letter) :
    directed ω u * directed ω u = 1 := by
  rw [← directed_add, add_self, directed_zero]

@[simp] private theorem directed_inv (ω : ℕ → Fin 3) (u : Letter) :
    (directed ω u)⁻¹ = directed ω u :=
  inv_eq_of_mul_eq_one_left (directed_mul_self ω u)

private theorem directed_conj (ω : ℕ → Fin 3) (u v : Letter) :
    directed ω u * directed ω v * directed ω u = directed ω v := by
  rw [← directed_add, ← directed_add]
  congr 1
  decide +revert

private theorem swap_mul_directed_mul (ω : ℕ → Fin 3) (u v : Letter) :
    swap * directed ω u * (swap * directed ω v) =
      halves (directed (shift ω) u * rootPerm (chi (ω 0) v),
        rootPerm (chi (ω 0) u) * directed (shift ω) v) := by
  rw [directed_eq ω u, directed_eq ω v, swap_mul_halves, mul_assoc, ← mul_assoc swap swap,
    swap_mul_self, one_mul, ← map_mul, Prod.mk_mul_mk]

private theorem directed_mul_swap_sq (ω : ℕ → Fin 3) (u : Letter) :
    (directed ω u * swap) ^ 2 = halves (rootPerm (chi (ω 0) u) * directed (shift ω) u,
      directed (shift ω) u * rootPerm (chi (ω 0) u)) := by
  rw [pow_two, directed_eq, mul_assoc, ← mul_assoc swap, swap_mul_halves, mul_assoc, swap_mul_self,
    mul_one, ← map_mul, Prod.mk_mul_mk]

private theorem directed_mul_swap_pow_four {ω : ℕ → Fin 3} {u : Letter}
    (h : chi (ω 0) u = false) : (directed ω u * swap) ^ 4 = 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, directed_mul_swap_sq, h, pow_two, ← map_mul]
  simp

private theorem mul_pow_eq_one_comm {G : Type*} [Group G] {g h : G} {n : ℕ}
    (H : (g * h) ^ n = 1) : (h * g) ^ n = 1 := by
  simpa [H] using mul_pow_mul g h n

private theorem directed_mul_swap_pow_eight {ω : ℕ → Fin 3} {u : Letter}
    (h : chi (ω 1) u = false) : (directed ω u * swap) ^ 8 = 1 := by
  have h1 : (directed (shift ω) u * swap) ^ 4 = 1 := directed_mul_swap_pow_four h
  cases hc : chi (ω 0) u
  · rw [show 8 = 4 * 2 from rfl, pow_mul, directed_mul_swap_pow_four hc, one_pow]
  · rw [show 8 = 2 * 4 from rfl, pow_mul, directed_mul_swap_sq, hc, rootPerm_true, ← map_pow,
      Prod.pow_mk, h1, mul_pow_eq_one_comm h1, halves_one]

/-- Each of the three characters occurs infinitely often in the sequence. -/
private def Recurrent (ω : ℕ → Fin 3) : Prop := ∀ i n, ∃ m, n ≤ m ∧ ω m = i

private theorem Recurrent.shift {ω : ℕ → Fin 3} (hω : Recurrent ω) : Recurrent (shift ω) := by
  intro i n
  obtain ⟨_ | m, hm, rfl⟩ := hω i (n + 1)
  · omega
  · exact ⟨m, Nat.le_of_succ_le_succ hm, rfl⟩

private theorem directed_ne_rootPerm {ω : ℕ → Fin 3} (hω : Recurrent ω) {u : Letter}
    (hu : u ≠ (false, false)) (e : Bool) : directed ω u ≠ rootPerm e := by
  cases e with
  | true =>
    intro h
    simpa [directed_eq ω] using Equiv.congr_fun h [false]
  | false =>
    obtain ⟨i, hi⟩ := exists_chi_eq_true hu
    obtain ⟨n, -, rfl⟩ := hω i 0
    clear hω
    induction n generalizing ω with
    | zero =>
      intro h
      simpa [directed_eq ω, hi] using Equiv.congr_fun h [false, false]
    | succ n ih =>
      intro h
      rw [directed_eq] at h
      exact ih (ω := shift ω) hi (congrArg Prod.snd (halves_injective (h.trans halves_one.symm)))

private theorem chi_eq_false_of_pow_four {ω : ℕ → Fin 3} (hω : Recurrent ω) {u : Letter}
    (hu : u ≠ (false, false)) (h : (directed ω u * swap) ^ 4 = 1) : chi (ω 0) u = false := by
  by_contra hc
  rw [show 4 = 2 * 2 from rfl, pow_mul, directed_mul_swap_sq, Bool.not_eq_false _ |>.mp hc,
    ← map_pow, ← halves_one] at h
  have h1 : (directed (shift ω) u * swap) ^ 2 = 1 := congrArg Prod.snd (halves_injective h)
  rw [directed_mul_swap_sq, ← halves_one] at h1
  have h2 := congrArg Prod.snd (halves_injective h1)
  exact directed_ne_rootPerm hω.shift.shift hu _
    ((eq_inv_of_mul_eq_one_left h2).trans (rootPerm_inv _))

/-! ### Grigorchuk's groups -/

private abbrev F := FreeGroup (Option Letter)

/-- The action of a free group on the tree by the generators of Grigorchuk's group for a sequence:
the generator `none` acts by `swap` and the others by directed automorphisms. -/
private def act (ω : ℕ → Fin 3) : F →* P := FreeGroup.lift fun o => o.elim swap (directed ω)

@[simp] private theorem act_none (ω : ℕ → Fin 3) : act ω (.of none) = swap := by simp [act]

@[simp] private theorem act_some (ω : ℕ → Fin 3) (u : Letter) :
    act ω (.of (some u)) = directed ω u := by simp [act]

/-- The product of the elements `rootPerm e * directed ω u` over a list of pairs `(e, u)`. -/
private def word (ω : ℕ → Fin 3) (l : List (Bool × Letter)) : P :=
  (l.map fun p => rootPerm p.1 * directed ω p.2).prod

@[simp] private theorem word_nil (ω : ℕ → Fin 3) : word ω [] = 1 := rfl

@[simp] private theorem word_cons (ω : ℕ → Fin 3) (p : Bool × Letter) (l : List (Bool × Letter)) :
    word ω (p :: l) = rootPerm p.1 * directed ω p.2 * word ω l := by simp [word]

@[simp] private theorem word_append (ω : ℕ → Fin 3) (l m : List (Bool × Letter)) :
    word ω (l ++ m) = word ω l * word ω m := by simp [word]

private theorem exists_act_eq_word (ω : ℕ → Fin 3) (g : F) : ∃ l, act ω g = word ω l := by
  have h (o : Option Letter) :
      ∃ l, act ω (.of o) = word ω l ∧ (act ω (.of o))⁻¹ = word ω l := by
    cases o with
    | none => exact ⟨[(true, (false, false))], by simp⟩
    | some u => exact ⟨[(false, u)], by simp⟩
  induction g using FreeGroup.induction_on with
  | one => exact ⟨[], by simp⟩
  | of o => exact (h o).imp fun _ => And.left
  | inv_of o _ => exact (h o).imp fun _ hl => (map_inv _ _).trans hl.2
  | mul g g' hg hg' =>
    obtain ⟨l, hl⟩ := hg
    obtain ⟨l', hl'⟩ := hg'
    exact ⟨l ++ l', by simp [hl, hl']⟩

/-! ### Torsion -/

/-- The order of a group element divides a power of two. -/
private def IsTwoElement {G : Type*} [Group G] (g : G) : Prop := ∃ k : ℕ, g ^ 2 ^ k = 1

private theorem IsTwoElement.of_mul_self {G : Type*} [Group G] {g : G} (h : IsTwoElement (g * g)) :
    IsTwoElement g := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, by rw [pow_succ', pow_mul, pow_two, hk]⟩

private theorem IsTwoElement.inv {G : Type*} [Group G] {g : G} (h : IsTwoElement g) :
    IsTwoElement g⁻¹ :=
  h.imp fun k hk => by rw [inv_pow, hk, inv_one]

private theorem IsTwoElement.mul_comm {G : Type*} [Group G] {g h : G}
    (H : IsTwoElement (g * h)) : IsTwoElement (h * g) :=
  H.imp fun _ => mul_pow_eq_one_comm

private theorem IsTwoElement.halves {p q : P} (hp : IsTwoElement p) (hq : IsTwoElement q) :
    IsTwoElement (halves (p, q)) := by
  obtain ⟨k, hk⟩ := hp
  obtain ⟨l, hl⟩ := hq
  refine ⟨k + l, ?_⟩
  rw [← map_pow, Prod.pow_mk, pow_add, pow_mul, hk, pow_mul', hl, one_pow, one_pow, halves_one]

/-- A word with a trivial root factor is a `2`-element if all shorter words are. -/
private theorem isTwoElement_word_of_mem {ω : ℕ → Fin 3} {l : List (Bool × Letter)} {u : Letter}
    (h : (false, u) ∈ l) (ih : ∀ l' : List (Bool × Letter), l'.length < l.length →
      IsTwoElement (word ω l')) : IsTwoElement (word ω l) := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h
  suffices H : IsTwoElement (word ω (l₂ ++ l₁) * directed ω u) by
    rw [word_append, mul_assoc] at H
    simpa [mul_assoc] using H.mul_comm
  have hlen : (l₂ ++ l₁).length < (l₁ ++ (false, u) :: l₂).length := by simp; omega
  rcases List.eq_nil_or_concat (l₂ ++ l₁) with h | ⟨m, ⟨e, v⟩, h⟩ <;> rw [h] at hlen ⊢
  · exact ⟨1, by simp [pow_two]⟩
  · simpa [directed_add, mul_assoc] using ih (m ++ [(e, add v u)]) (by simpa using hlen)

private theorem word_double (ω : ℕ → Fin 3) (u : ℕ → Letter) (m : ℕ) :
    word ω ((List.range (2 * m)).map fun i => (true, u i)) =
      halves ((word (shift ω)
          ((List.range m).map fun i => (chi (ω 0) (u (2 * i + 1)), u (2 * i))).reverse)⁻¹,
        word (shift ω) ((List.range m).map fun i => (chi (ω 0) (u (2 * i)), u (2 * i + 1)))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.range_succ, List.map_append, List.map_append, word_append, word_append, ih, mul_assoc]
    simp only [List.map_cons, List.map_nil, word_cons, word_nil, mul_one, rootPerm_true]
    rw [swap_mul_directed_mul, ← map_mul, Prod.mk_mul_mk]
    simp [mul_assoc]

/-- A word without trivial root factors is read off a periodic sequence. -/
private theorem exists_periodic {l : List (Bool × Letter)} (h : ¬ ∃ v, (false, v) ∈ l) :
    ∃ u : ℕ → Letter, (∀ i, u (i + l.length) = u i) ∧
      l = (List.range l.length).map fun i => (true, u i) := by
  refine ⟨fun i => (l.getD (i % l.length) (true, (false, false))).2, fun i => by simp, ?_⟩
  apply List.ext_getElem (by simp)
  intro i hi _
  have : l[i].1 = true := by
    by_contra hf
    exact h ⟨l[i].2, by simp [← Bool.not_eq_true _ |>.mp hf]⟩
  simp [Nat.mod_eq_of_lt hi, hi, ← this]

/-- Let `v` be a letter of a word of odd length. The word is a `2`-element if it is one in case it
has a trivial root factor, and if every word of the same length for the shifted sequence that has
the letter `v` and the root factor `chi (ω 0) v` is one. -/
private theorem isTwoElement_word_of_odd {ω : ℕ → Fin 3} {l : List (Bool × Letter)} {m : ℕ}
    (hl : l.length = 2 * m + 1) (hf : (∃ v, (false, v) ∈ l) → IsTwoElement (word ω l)) {e : Bool}
    {v : Letter} (hv : (e, v) ∈ l) (H : ∀ l' : List (Bool × Letter), l'.length = l.length →
      (∃ x, (chi (ω 0) v, x) ∈ l') → (∃ x, (x, v) ∈ l') → IsTwoElement (word (shift ω) l')) :
    IsTwoElement (word ω l) := by
  by_cases h : ∃ v, (false, v) ∈ l
  · exact hf h
  obtain ⟨u, hu, hlu⟩ := exists_periodic h
  clear hf h
  generalize l.length = n at *
  subst hlu
  obtain ⟨i, hi, hv⟩ := List.mem_map.mp hv
  obtain ⟨-, rfl⟩ := Prod.mk.inj hv
  rw [List.mem_range] at hi
  have h (b : ℕ) (hb : b < 2) : ∃ j < n, u (2 * j + b) = u i := by
    by_cases hib : i % 2 = b
    · exact ⟨i / 2, by omega, congrArg u (by omega)⟩
    · exact ⟨(i + n) / 2, by omega, (congrArg u (by omega)).trans (hu i)⟩
  obtain ⟨j, hj, hju : u (2 * j) = u i⟩ := h 0 (by omega)
  obtain ⟨k, hk, hku⟩ := h 1 (by omega)
  apply IsTwoElement.of_mul_self
  have hd : (List.range n).map (fun i => (true, u i)) ++ (List.range n).map (fun i => (true, u i)) =
      (List.range (2 * n)).map fun i => (true, u i) := by
    rw [two_mul, List.range_add, List.map_append, List.map_map]
    simp [Function.comp_def, add_comm n, hu]
  rw [← word_append, hd, word_double]
  exact (H _ (by simp) ⟨u (2 * k), by grind⟩ ⟨chi (ω 0) (u (2 * j + 1)), by grind⟩).inv.halves
    (H _ (by simp) ⟨u (2 * j + 1), by grind⟩ ⟨chi (ω 0) (u (2 * k)), by grind⟩)

private theorem isTwoElement_word {ω : ℕ → Fin 3} (hω : Recurrent ω) (l : List (Bool × Letter)) :
    IsTwoElement (word ω l) := by
  induction hn : l.length using Nat.strong_induction_on generalizing ω l with
  | ind n ih =>
    have red {ω : ℕ → Fin 3} (hω : Recurrent ω) {l : List (Bool × Letter)} (hl : l.length = n)
        (h : ∃ v, (false, v) ∈ l) : IsTwoElement (word ω l) :=
      isTwoElement_word_of_mem h.choose_spec fun l' hl' => ih _ (hl ▸ hl') hω l' rfl
    by_cases hl : l = []
    · exact ⟨0, by simp [hl]⟩
    rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
    · by_cases hf : ∃ v, (false, v) ∈ l
      · exact red hω hn hf
      have hm0 : m < n := by
        have := List.length_pos_iff.mpr hl
        omega
      obtain ⟨u, -, hu⟩ := exists_periodic hf
      rw [hu, hn, hm, word_double]
      exact (ih m hm0 hω.shift _ (by simp)).inv.halves (ih m hm0 hω.shift _ (by simp))
    have odd (j : ℕ) : ∀ {ω : ℕ → Fin 3}, Recurrent ω → ∀ {l : List (Bool × Letter)},
        l.length = n → ∀ {e v}, (e, v) ∈ l → chi (ω j) v = false → IsTwoElement (word ω l) := by
      induction j with
      | zero =>
        intro ω hω l hl e v hv hj
        exact isTwoElement_word_of_odd (hl.trans hm) (red hω hl) hv fun l' hl' h _ =>
          red hω.shift (hl'.trans hl) (hj ▸ h)
      | succ j ihj =>
        intro ω hω l hl e v hv hj
        exact isTwoElement_word_of_odd (hl.trans hm) (red hω hl) hv fun l' hl' _ h =>
          ihj hω.shift (hl'.trans hl) h.choose_spec hj
    obtain ⟨⟨e, v⟩, hv⟩ := List.exists_mem_of_ne_nil l hl
    obtain ⟨i, hi⟩ := exists_chi_eq_false v
    obtain ⟨j, -, rfl⟩ := hω i 0
    exact odd j hω hn hv hi

/-- If each character occurs infinitely often, then Grigorchuk's group is a `2`-group. -/
private theorem isPGroup_range_act {ω : ℕ → Fin 3} (hω : Recurrent ω) :
    IsPGroup 2 (act ω).range := by
  rintro ⟨_, g, rfl⟩
  obtain ⟨l, hl⟩ := exists_act_eq_word ω g
  exact (isTwoElement_word hω l).imp fun k hk => Subtype.ext (by simpa [hl] using hk)

/-! ### Centralizers -/

private theorem exists_act_eq_halves (ω : ℕ → Fin 3) (g : F) : ∃ p q : F, ∃ e,
    act ω g = halves (act (shift ω) p, act (shift ω) q) * rootPerm e := by
  obtain ⟨l, hl⟩ := exists_act_eq_word ω g
  rw [hl]
  clear hl g
  induction l with
  | nil => exact ⟨1, 1, false, by simp⟩
  | cons x l ih =>
    obtain ⟨p, q, e, h⟩ := ih
    obtain ⟨d, u⟩ := x
    obtain ⟨r, hr⟩ : ∃ r, act (shift ω) r = rootPerm (chi (ω 0) u) := by
      cases chi (ω 0) u
      · exact ⟨1, map_one _⟩
      · exact ⟨.of none, act_none _⟩
    have h1 : directed ω u * word ω l =
        halves (act (shift ω) (r * p), act (shift ω) (.of (some u) * q)) * rootPerm e := by
      rw [h, directed_eq, ← mul_assoc, ← map_mul, Prod.mk_mul_mk, map_mul, map_mul, hr, act_some]
    rw [word_cons, mul_assoc, h1]
    cases d
    · exact ⟨_, _, e, one_mul _⟩
    · exact ⟨_, _, !e, by
        rw [rootPerm_true, ← mul_assoc, swap_mul_halves, mul_assoc, ← Bool.true_xor, rootPerm_xor,
          rootPerm_true]⟩

private theorem act_nil (ω : ℕ → Fin 3) (g : F) : act ω g [] = [] := by
  obtain ⟨p, q, e, h⟩ := exists_act_eq_halves ω g
  simp [h]

private theorem exists_eq_halves {φ ψ : F →* P} (h : ∀ o, ∃ p, φ (.of o) = halves (p, ψ (.of o)))
    (g : F) : ∃ p, φ g = halves (p, ψ g) := by
  choose p hp using h
  have : φ = halves.comp ((FreeGroup.lift p).prod ψ) :=
    FreeGroup.ext_hom _ _ fun o => by simp [hp]
  exact ⟨FreeGroup.lift p g, DFunLike.congr_fun this g⟩

/-- An endomorphism of the free group lifting elements to the half of the tree below `true`. -/
private def lift (i : Fin 3) : F →* F := FreeGroup.lift fun o =>
  o.elim (.of none * .of (some (kerLetter (i + 1))) * .of none) fun u => .of (some u)

private theorem exists_act_lift (ω : ℕ → Fin 3) (g : F) :
    ∃ p, act ω (lift (ω 0) g) = halves (p, act (shift ω) g) := by
  refine exists_eq_halves (φ := (act ω).comp (lift (ω 0))) (fun o => ?_) g
  cases o with
  | none =>
    have : chi (ω 0) (kerLetter (ω 0 + 1)) = true := by
      simp [← Bool.not_eq_false, chi_kerLetter_iff]
    refine ⟨directed (shift ω) (kerLetter (ω 0 + 1)), ?_⟩
    simp [lift, directed_eq ω, mul_assoc, this]
  | some u => exact ⟨rootPerm (chi (ω 0) u), by simpa [lift] using directed_eq ω u⟩

/-- An element commuting with every conjugate of a nontrivial directed automorphism is trivial. -/
private theorem act_eq_one_of_commute {ω : ℕ → Fin 3} (hω : Recurrent ω) {u : Letter}
    (hu : u ≠ (false, false)) (g : F)
    (h : ∀ t : F, Commute (act ω g) (act ω t * directed ω u * (act ω t)⁻¹)) : act ω g = 1 := by
  ext1 w
  rw [Equiv.Perm.one_apply]
  induction w generalizing ω g with
  | nil => exact act_nil ω g
  | cons x w ih =>
    have key (t : F) : ∃ r, act ω (lift (ω 0) t) * directed ω u * (act ω (lift (ω 0) t))⁻¹ =
        halves (r, act (shift ω) t * directed (shift ω) u * (act (shift ω) t)⁻¹) := by
      obtain ⟨r, hr⟩ := exists_act_lift ω t
      exact ⟨_, by rw [hr, directed_eq, ← map_inv, ← map_mul, ← map_mul]; rfl⟩
    obtain ⟨p, q, e, hg⟩ := exists_act_eq_halves ω g
    cases e with
    | false =>
      rw [rootPerm_false, mul_one] at hg
      have hq : act (shift ω) q w = w := by
        refine ih hω.shift q fun t => ?_
        obtain ⟨r, hr⟩ := key t
        have := h (lift (ω 0) t)
        rw [hg, hr] at this
        exact (Commute.of_map halves_injective this).map (MonoidHom.snd P P)
      have hp : act (shift ω) p w = w := by
        refine ih hω.shift p fun t => ?_
        obtain ⟨r, hr⟩ := key t
        have := h (.of none * lift (ω 0) t)
        rw [map_mul, act_none, mul_inv_rev, swap_inv, ← mul_assoc, mul_assoc swap,
          mul_assoc swap, hr, mul_assoc, swap_mul_halves_mul_swap, hg] at this
        exact (Commute.of_map halves_injective this).map (MonoidHom.fst P P)
      cases x <;> simp [hg, hp, hq]
    | true =>
      exfalso
      have h1 := (h 1).eq
      rw [hg, map_one, one_mul, inv_one, mul_one, directed_eq, rootPerm_true, mul_assoc,
        swap_mul_halves, ← mul_assoc, ← mul_assoc, mul_left_inj, ← map_mul, ← map_mul] at h1
      have h2 : act (shift ω) p * directed (shift ω) u = rootPerm (chi (ω 0) u) * act (shift ω) p :=
        congrArg Prod.fst (halves_injective h1)
      cases hc : chi (ω 0) u
      · rw [hc, rootPerm_false, one_mul, mul_eq_left] at h2
        exact directed_ne_rootPerm hω.shift hu false h2
      · have h3 := Equiv.congr_fun h2 [false]
        obtain ⟨v, hv⟩ : ∃ v, act (shift ω) p [false] = v := ⟨_, rfl⟩
        rw [hc, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, directed_eq] at h3
        cases v with
        | nil => simpa using (act (shift ω) p).injective (hv.trans (act_nil _ p).symm)
        | cons y v => cases y <;> simp [hv] at h3

/-- Suppose that `φ g` acts on the half of the tree below `true` as `act (shift ω) g` for every `g`.
Then `act (shift ω) g` is trivial exactly when `φ g` commutes with the conjugates by all `φ t` of
the directed automorphism of `kerLetter (ω 0)`. -/
private theorem act_shift_eq_one_iff {ω : ℕ → Fin 3} (hω : Recurrent ω) {φ : F → P}
    (hφ : ∀ g, ∃ p, φ g = halves (p, act (shift ω) g)) (g : F) :
    act (shift ω) g = 1 ↔ ∀ t, ⁅φ g, φ t * directed ω (kerLetter (ω 0)) * (φ t)⁻¹⁆ = 1 := by
  obtain ⟨p, hp⟩ := hφ g
  have key (t : F) : φ t * directed ω (kerLetter (ω 0)) * (φ t)⁻¹ = halves (1,
      act (shift ω) t * directed (shift ω) (kerLetter (ω 0)) * (act (shift ω) t)⁻¹) := by
    obtain ⟨r, hr⟩ := hφ t
    rw [hr, directed_eq, chi_kerLetter_iff.mpr rfl, rootPerm_false, ← map_inv, ← map_mul,
      ← map_mul]
    simp
  simp only [commutatorElement_eq_one_iff_commute, key, hp]
  constructor
  · intro h t
    rw [h]
    exact Commute.map (Prod.ext (by simp) (by simp)) halves
  · exact fun h => act_eq_one_of_commute hω.shift (kerLetter_ne (ω 0)) g fun t =>
      (Commute.of_map halves_injective (h t)).map (MonoidHom.snd P P)

private theorem zero_eq_of_act_ker_eq {ω τ : ℕ → Fin 3} (hτ : Recurrent τ)
    (h : (act ω).ker = (act τ).ker) : ω 0 = τ 0 := by
  have h1 : (.of (some (kerLetter (ω 0))) * .of none : F) ^ 4 ∈ (act ω).ker := by
    simpa [MonoidHom.mem_ker] using directed_mul_swap_pow_four (chi_kerLetter_iff.mpr rfl)
  rw [h, MonoidHom.mem_ker, map_pow, map_mul, act_none, act_some] at h1
  exact (chi_kerLetter_iff.mp (chi_eq_false_of_pow_four hτ (kerLetter_ne _) h1)).symm

/-- The kernel of the action determines the sequence. -/
private theorem eq_of_act_ker_eq {ω τ : ℕ → Fin 3} (hω : Recurrent ω) (hτ : Recurrent τ)
    (h : (act ω).ker = (act τ).ker) : ω = τ := by
  funext n
  induction n generalizing ω τ with
  | zero => exact zero_eq_of_act_ker_eq hτ h
  | succ n ih =>
    refine ih hω.shift hτ.shift ?_
    ext g
    have key {ω : ℕ → Fin 3} (hω : Recurrent ω) : g ∈ (act (shift ω)).ker ↔ ∀ t, ⁅lift (ω 0) g,
        lift (ω 0) t * .of (some (kerLetter (ω 0))) * (lift (ω 0) t)⁻¹⁆ ∈ (act ω).ker := by
      simp only [MonoidHom.mem_ker, act_shift_eq_one_iff hω (exists_act_lift ω),
        map_commutatorElement, map_mul, map_inv, act_some]
    rw [key hω, key hτ, h, zero_eq_of_act_ker_eq hτ h]

/-! ### Actions of the triangle group -/

/-- The sequence made of the blocks `0, 1, 2, x`, where `x` is `1` for the blocks whose index lies
in the set and `0` for the others. -/
private noncomputable def seq (A : Set ℕ) (n : ℕ) : Fin 3 :=
  open Classical in
  if n % 4 = 1 then 1 else if n % 4 = 2 then 2 else if n % 4 = 3 ∧ n / 4 ∈ A then 1 else 0

private theorem recurrent_seq (A : Set ℕ) : Recurrent (seq A) := by
  intro i n
  refine ⟨4 * n + i, by omega, ?_⟩
  fin_cases i <;> simp [seq, Nat.add_mod]

private theorem seq_injective : Function.Injective seq := by
  intro A B h
  ext n
  have h1 := congrFun h (4 * n + 3)
  have h2 : (4 * n + 3) / 4 = n := by omega
  simp only [seq, Nat.mul_add_mod, h2] at h1
  by_cases hA : n ∈ A <;> by_cases hB : n ∈ B <;> simp_all

@[simp] private theorem seq_zero (A : Set ℕ) : seq A 0 = 0 := by simp [seq]

@[simp] private theorem seq_one (A : Set ℕ) : seq A 1 = 1 := by simp [seq]

/-- The action of the triangle group on the tree given by the sequence of a set. Its image lies in
Grigorchuk's group for that sequence. -/
private noncomputable def triangleAct (A : Set ℕ) : wiegoldGroup →* P :=
  PresentedGroup.toGroup
    (f := ![directed (seq A) (kerLetter 2), directed (seq A) (kerLetter 0) * swap]) (by
      have h : directed (seq A) (kerLetter 2) * (directed (seq A) (kerLetter 0) * swap) =
          directed (seq A) (kerLetter 1) * swap := by
        rw [← mul_assoc, ← directed_add]
        rfl
      rintro _ (rfl | rfl | rfl)
      · simp [pow_two]
      · simpa using directed_mul_swap_pow_four (chi_kerLetter_iff.mpr (seq_zero A))
      · simpa [h] using directed_mul_swap_pow_eight (chi_kerLetter_iff.mpr (seq_one A)))

/-- The generator $x$ of the triangle group. -/
private abbrev gx : wiegoldGroup := PresentedGroup.of 0

/-- The generator $y$ of the triangle group. -/
private abbrev gy : wiegoldGroup := PresentedGroup.of 1

@[simp] private theorem triangleAct_gx (A : Set ℕ) :
    triangleAct A gx = directed (seq A) (kerLetter 2) := by simp [triangleAct]

@[simp] private theorem triangleAct_gy (A : Set ℕ) :
    triangleAct A gy = directed (seq A) (kerLetter 0) * swap := by simp [triangleAct]

private theorem range_triangleAct_le (A : Set ℕ) :
    (triangleAct A).range ≤ (act (seq A)).range := by
  rintro _ ⟨z, rfl⟩
  refine PresentedGroup.generated_by _ ((act (seq A)).range.comap (triangleAct A)) (fun i => ?_) z
  fin_cases i
  · exact ⟨.of (some (kerLetter 2)), by simp⟩
  · exact ⟨.of (some (kerLetter 0)) * .of none, by simp⟩

/-- Conjugation by the directed automorphism of `kerLetter 0` preserves the image of the triangle
group, uniformly in the sequence. -/
private theorem exists_triangleAct_eq_conj (z : wiegoldGroup) :
    ∃ z', ∀ A : Set ℕ, triangleAct A z' =
      directed (seq A) (kerLetter 0) * triangleAct A z * (directed (seq A) (kerLetter 0))⁻¹ := by
  let Φ := MonoidHom.pi triangleAct
  let D (A : Set ℕ) : P := directed (seq A) (kerLetter 0)
  have h : z ∈ Φ.range.comap ((MulAut.conj D).toMonoidHom.comp Φ) := by
    refine PresentedGroup.generated_by _ _ (fun i => ?_) z
    fin_cases i
    · exact ⟨gx, funext fun A => by simp [Φ, D, directed_conj]⟩
    · exact ⟨gy⁻¹, funext fun A => by simp [Φ, D, ← mul_assoc]⟩
  exact h.imp fun z' => congrFun

/-- A homomorphism to the triangle group lifting elements to the half of the tree below `true`. -/
private def triangleLift : F →* wiegoldGroup := FreeGroup.lift fun
  | none => gy⁻¹ * gx * gy
  | some (false, false) => 1
  | some (false, true) => gy ^ 2
  | some (true, false) => gx * gy ^ 2
  | some (true, true) => gx

private theorem exists_triangleAct_lift (A : Set ℕ) (g : F) :
    ∃ p, triangleAct A (triangleLift g) = halves (p, act (shift (seq A)) g) := by
  have hx : triangleAct A gx = halves (swap, directed (shift (seq A)) (kerLetter 2)) := by
    rw [triangleAct_gx, directed_eq, seq_zero]
    rfl
  have hy : triangleAct A gy ^ 2 =
      halves (directed (shift (seq A)) (kerLetter 0), directed (shift (seq A)) (kerLetter 0)) := by
    rw [triangleAct_gy, directed_mul_swap_sq, seq_zero, chi_kerLetter_iff.mpr rfl]
    simp
  have hyxy : (triangleAct A gy)⁻¹ * triangleAct A gx * triangleAct A gy =
      halves (directed (shift (seq A)) (kerLetter 2), swap) := by
    conv_rhs =>
      rw [← swap_mul_halves_mul_swap, ← hx, triangleAct_gx, ← directed_conj _ (kerLetter 0)]
    simp [mul_assoc]
  refine exists_eq_halves (φ := (triangleAct A).comp triangleLift) (fun o => ?_) g
  rcases o with _ | ⟨_ | _, _ | _⟩ <;>
    simp only [MonoidHom.comp_apply, triangleLift, FreeGroup.lift_apply_of, map_mul, map_pow,
      map_inv, map_one, act_none, act_some]
  · exact ⟨_, hyxy⟩
  · exact ⟨1, by simp⟩
  · exact ⟨_, hy⟩
  · refine ⟨swap * directed (shift (seq A)) (kerLetter 0), ?_⟩
    rw [hx, hy, ← map_mul, Prod.mk_mul_mk, ← directed_add]
    rfl
  · exact ⟨_, hx⟩

private theorem triangleAct_ker_injective : Function.Injective fun A => (triangleAct A).ker := by
  intro A B h
  have h' : (act (shift (seq A))).ker = (act (shift (seq B))).ker := by
    ext g
    have key (t : F) : ∃ z, ∀ A, ⁅triangleAct A (triangleLift g), triangleAct A (triangleLift t) *
        directed (seq A) (kerLetter (seq A 0)) * (triangleAct A (triangleLift t))⁻¹⁆ =
          triangleAct A z := by
      generalize triangleLift g = x, triangleLift t = y
      obtain ⟨z, hz⟩ := exists_triangleAct_eq_conj (y⁻¹ * x⁻¹ * y)
      refine ⟨x * y * z * y⁻¹, fun A => ?_⟩
      rw [map_mul, map_mul, map_mul, hz, seq_zero]
      simp only [map_mul, map_inv]
      group
    choose z hz using key
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker,
      act_shift_eq_one_iff (recurrent_seq A) (exists_triangleAct_lift A),
      act_shift_eq_one_iff (recurrent_seq B) (exists_triangleAct_lift B)]
    simp only [hz]
    exact forall_congr' fun t => SetLike.ext_iff.mp h (z t)
  have h1 := eq_of_act_ker_eq (recurrent_seq A).shift (recurrent_seq B).shift h'
  refine seq_injective (funext fun n => ?_)
  cases n with
  | zero => simp
  | succ n => exact congrFun h1 n

/-- Grigorchuk's group for any sequence is transitive on the words of each length. -/
private theorem exists_act_replicate_eq (n : ℕ) (ω : ℕ → Fin 3) (v : List Bool)
    (hv : v.length = n) : ∃ g : F, act ω g (List.replicate n true) = v := by
  induction n generalizing ω v with
  | zero => exact ⟨1, by simp [List.length_eq_zero_iff.mp hv]⟩
  | succ n ih =>
    rcases v with _ | ⟨x, v⟩
    · simp at hv
    obtain ⟨g, hg⟩ := ih (shift ω) v (by simpa using hv)
    obtain ⟨p, hp⟩ := exists_act_lift ω g
    cases x
    · exact ⟨.of none * lift (ω 0) g, by simp [hp, List.replicate_succ, hg]⟩
    · exact ⟨lift (ω 0) g, by simp [hp, List.replicate_succ, hg]⟩

private theorem infinite_range_triangleAct (A : Set ℕ) : Infinite (triangleAct A).range := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  let n := Nat.card (triangleAct A).range
  let f (g : (triangleAct A).range) : List Bool := (g.1 (true :: List.replicate n true)).tail
  have hf : {v : List Bool | v.length = n} ⊆ Set.range f := by
    intro v hv
    obtain ⟨g, hg⟩ := exists_act_replicate_eq n (shift (seq A)) v hv
    obtain ⟨p, hp⟩ := exists_triangleAct_lift A g
    exact ⟨⟨_, triangleLift g, rfl⟩, by simp [f, hp, hg]⟩
  have h1 := (Nat.card_mono (Set.finite_range f) hf).trans (Finite.card_range_le f)
  have h2 : Nat.card (List.Vector Bool n) = 2 ^ n := by simp [Nat.card_eq_fintype_card, card_vector]
  exact absurd n.lt_two_pow_self (not_lt.mpr (h2.symm.trans_le h1))

/-! ### Quotients of the triangle group -/

private theorem countable_quotient (N : Subgroup wiegoldGroup) : Countable (wiegoldGroup ⧸ N) := by
  have h0 : Countable (FreeGroup (Fin 2)) := Quot.mk_surjective.countable
  have h1 : Countable wiegoldGroup := (PresentedGroup.mk_surjective _).countable
  exact QuotientGroup.mk_surjective.countable

/--
**Uncountably many infinite 2-group quotients of the (2, 4, 8) triangle group (Kourovka 16.101).**
Let $\Gamma$ be the group with generators $x$ and $y$ and defining relations $x^2 = 1$, $y^4 = 1$
and $(xy)^8 = 1$. Then $\Gamma$ has a family of normal subgroups $N_i$, indexed by an uncountable
set $I$, such that for each $i \in I$ the group $\Gamma / N_i$ is infinite and all its elements have
order a power of $2$, and such that for distinct $i, j \in I$ the groups $\Gamma / N_i$ and
$\Gamma / N_j$ are not isomorphic. This answers a question of J. Wiegold affirmatively.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 16.101 (J. Wiegold) (not read;
unverified); resolution: R. I. Grigorchuk, Algebra Discrete Math. 2009, no. 4, 78-96; A. Minasyan,
A. Yu. Olshanskii and D. Sonkin, Periodic quotients of hyperbolic and large groups, Groups Geom.
Dyn. 3 (2009), no. 3, 423-452, arXiv:0804.3328; Minasyan, Olshanskii and Sonkin, abstract (continua
of pairwise non-isomorphic periodic quotients, with a positive answer to Wiegold's question),
https://arxiv.org/abs/0804.3328.
-/
theorem uncountablyManyInfiniteTwoGroupQuotients_holds :
    uncountablyManyInfiniteTwoGroupQuotients := by
  let N (A : Set ℕ) : Subgroup wiegoldGroup := (triangleAct A).ker
  let s : Setoid (Set ℕ) :=
    { r := fun A B => Nonempty ((wiegoldGroup ⧸ N A) ≃* (wiegoldGroup ⧸ N B))
      iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩ }
  have hfiber (B : Set ℕ) : {A | s.r A B}.Countable := by
    have := countable_quotient (N B)
    have : Countable (wiegoldGroup →* wiegoldGroup ⧸ N B) :=
      Function.Injective.countable (f := fun φ (i : Fin 2) => φ (PresentedGroup.of i))
        fun φ ψ h => PresentedGroup.ext (congrFun h)
    refine ((Set.countable_range fun φ : wiegoldGroup →* wiegoldGroup ⧸ N B => φ.ker).preimage
      triangleAct_ker_injective).mono ?_
    rintro A ⟨e⟩
    refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' (N A)), ?_⟩
    ext g
    simp [N]
  refine ⟨Quotient s, ?_, fun i => N i.out, fun i => inferInstance, fun i => ⟨?_, ?_⟩, ?_⟩
  · have : Uncountable (Set ℕ) :=
      uncountable_iff_forall_not_surjective.mpr Function.cantor_surjective
    rw [← not_countable_iff]
    intro hc
    refine Set.not_countable_univ (α := Set ℕ) ((Set.countable_iUnion fun i : Quotient s =>
      hfiber i.out).mono fun A _ => Set.mem_iUnion.mpr ⟨Quotient.mk s A, ?_⟩)
    exact s.symm (Quotient.mk_out (s := s) A)
  · exact (QuotientGroup.quotientKerEquivRange _).toEquiv.infinite_iff.mpr
      (infinite_range_triangleAct i.out)
  · exact ((isPGroup_range_act (recurrent_seq i.out)).to_le (range_triangleAct_le _)).of_equiv
      (QuotientGroup.quotientKerEquivRange _).symm
  · exact fun i j h => Quotient.out_equiv_out.mp h

end MathlibExt.GroupTheory.TriangleGroupTwoGroupQuotientsKourovka16Problem101Wanted
