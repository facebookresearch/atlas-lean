/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.PolarTransform

/-!
# Reversible histories across a polar sibling merge

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Proposition 16.5.6(5)–(6), second equalities, and Lemma
16.5.8, pp. 329–330.
-/

public section

namespace InformationTheory.PolarSibling

open PolarTransform

/-- **Completed sibling rows as a flat polar prefix.**
For a natural number $k$, this is the bijection that sends a pair $(u, v)$ of binary strings
$u = (u_0, \dots, u_{k-1})$ and $v = (v_0, \dots, v_{k-1})$ to the binary string
$z = (z_0, \dots, z_{2k-1})$ with $z_{2j} = u_j \oplus v_j$ and $z_{2j+1} = v_j$ for
$0 \le j < k$, where $\oplus$ is exclusive or.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.1, equation (16.11), p. 326, and §16.5.2, Lemma 16.5.8, p. 330. -/
@[expose] def completedEquiv (k : ℕ) : ((Fin k → Bool) × (Fin k → Bool)) ≃ (Fin (k * 2) → Bool) :=
  (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ ↦ Bool) (fun _ ↦ Bool)).symm.trans <|
    (Equiv.piCongrRight (fun _ ↦ polarBits.trans (finTwoArrowEquiv Bool).symm)).trans <|
    (Equiv.curry (Fin k) (Fin 2) Bool).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl Bool))

/-- **Completed histories with a current XOR.**
For a natural number $k$, this is the bijection that sends a pair $(u, v)$ of binary strings
$u = (u_0, \dots, u_{k-1})$ and $v = (v_0, \dots, v_{k-1})$, together with a bit $b$, to the
binary string $z = (z_0, \dots, z_{2k})$ with $z_{2j} = u_j \oplus v_j$ and $z_{2j+1} = v_j$ for
$0 \le j < k$, and $z_{2k} = b$, where $\oplus$ is exclusive or.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.1, equation (16.11), p. 326, and §16.5.2, Proposition 16.5.6(6)
and Lemma 16.5.8, pp. 329–330. -/
@[expose] def extendedEquiv (k : ℕ) :
    (((Fin k → Bool) × (Fin k → Bool)) × Bool) ≃ (Fin (k * 2 + 1) → Bool) :=
  ((completedEquiv k).prodCongr (Equiv.refl Bool)).trans <|
    (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ ↦ Bool))

/-- **Slot values at a sibling merge.**
For a natural number $n$, let $u = (u_0, \dots, u_{n-1})$ and $v = (v_0, \dots, v_{n-1})$ be
binary strings, let $0 \le i < n$, and let $z = (z_0, \dots, z_{2n-1})$ be the image of $(u, v)$
under the bijection `completedEquiv` for strings of length $n$. Then $z_{2i} = u_i \oplus v_i$
and $z_{2i+1} = v_i$, where $\oplus$ is exclusive or.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.1, equation (16.11), p. 326. -/
theorem slot_values {n : ℕ} (i : Fin n) (w : (Fin n → Bool) × (Fin n → Bool)) :
    completedEquiv n w (finProdFinEquiv (i, 0)) = (w.1 i ^^ w.2 i) ∧
    completedEquiv n w (finProdFinEquiv (i, 1)) = w.2 i := by
  have h (b : Fin 2) : finProdFinEquiv.symm (finProdFinEquiv (i, b)) = (i, b) :=
    finProdFinEquiv.symm_apply_apply _
  change (finTwoArrowEquiv Bool).symm (polarBits (w.1 (finProdFinEquiv.symm _).1,
    w.2 (finProdFinEquiv.symm _).1)) (finProdFinEquiv.symm _).2 = _ ∧ _
  constructor <;> simp [completedEquiv, Equiv.arrowCongr, h, finTwoArrowEquiv, polarBits]

/-- **Original histories before a sibling row.**
For a natural number $n$, binary strings $u = (u_0, \dots, u_{n-1})$ and
$v = (v_0, \dots, v_{n-1})$, and a natural number $i < n$, this is the pair
$((u_0, \dots, u_{i-1}), (v_0, \dots, v_{i-1}))$ of binary strings of length $i$: each of $u$
and $v$ restricted to its indices strictly below $i$, so neither $u_i$ nor $v_i$ is included
(both strings are empty when $i = 0$).

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Lemma 16.5.8, p. 330. -/
@[expose] def oldHistories {n : ℕ} (i : Fin n) (w : (Fin n → Bool) × (Fin n → Bool)) :
    (Fin i.val → Bool) × (Fin i.val → Bool) :=
  (fun a ↦ w.1 (a.castLE i.isLt.le), fun a ↦ w.2 (a.castLE i.isLt.le))

/-- **Actual flat prefixes at both sibling slots.**
For a natural number $n$, let $u = (u_0, \dots, u_{n-1})$ and $v = (v_0, \dots, v_{n-1})$ be
binary strings and let $0 \le i < n$; write $\oplus$ for exclusive or. For binary strings $x, y$
of length $m$, let $C_m(x, y)$ be the binary string of length $2m$ with entry $x_j \oplus y_j$ at
position $2j$ and entry $y_j$ at position $2j+1$ for $0 \le j < m$ (positions counted from $0$),
and for a bit $b$ let $E_m((x, y), b)$ be the binary string of length $2m+1$ whose first $2m$
entries are $C_m(x, y)$ and whose entry at position $2m$ is $b$. Let $z = C_n(u, v)$, and write
$z_{<l} = (z_0, \dots, z_{l-1})$, $u_{<i} = (u_0, \dots, u_{i-1})$ and
$v_{<i} = (v_0, \dots, v_{i-1})$ (empty when $l = 0$ or $i = 0$). Then
$z_{<2i} = C_i(u_{<i}, v_{<i})$ and $z_{<2i+1} = E_i((u_{<i}, v_{<i}), u_i \oplus v_i)$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.1, equation (16.11), p. 326, and §16.5.2, Lemma 16.5.8 and
Proposition 16.5.6(6), pp. 329–330. The source states the pairwise step and that, within a
sibling class, the histories of consecutive layers determine each other, in its own sibling
indexing; it does not state the interleaved prefix identities above.
-/
theorem recode_prefixes {n : ℕ} (i : Fin n) (w : (Fin n → Bool) × (Fin n → Bool)) :
    let z := completedEquiv n w
    (fun a : Fin (i.val * 2) ↦ z (a.castLE (by omega))) = completedEquiv i.val (oldHistories i w) ∧
      (fun a : Fin (i.val * 2 + 1) ↦ z (a.castLE (by omega))) =
        extendedEquiv i.val (oldHistories i w, w.1 i ^^ w.2 i) := by
  intro z
  have hfirst : (fun a : Fin (i.val * 2) ↦ z (a.castLE (by omega))) =
      completedEquiv i.val (oldHistories i w) := rfl
  refine ⟨hfirst, funext fun a ↦ ?_⟩
  refine Fin.lastCases ?_ (fun b ↦ ?_) a
  · change z _ = Fin.snoc (α := fun _ ↦ Bool)
      (completedEquiv i.val (oldHistories i w)) (w.1 i ^^ w.2 i) _
    rw [Fin.snoc_last]
    convert (slot_values i w).1 using 1
    congr 1; apply Fin.ext; simp [finProdFinEquiv]; omega
  · change z (b.castSucc.castLE _) =
      Fin.snoc (α := fun _ ↦ Bool) (completedEquiv i.val (oldHistories i w)) _ b.castSucc
    rw [Fin.snoc_castSucc]; exact congrFun hfirst b

/-- **Joint laws before and after recoding each sibling history.**
Let $n$ be a natural number, let $P$ be any probability law of a pair $(U, V)$ of binary strings
$U = (U_0, \dots, U_{n-1})$ and $V = (V_0, \dots, V_{n-1})$, and let $0 \le i < n$; write $\oplus$
for exclusive or. For binary strings $x, y$ of length $m$, let $C_m(x, y)$ be the binary string
of length $2m$ with entry $x_j \oplus y_j$ at position $2j$ and entry $y_j$ at position $2j+1$
for $0 \le j < m$ (positions counted from $0$), and for a bit $b$ let $E_m((x, y), b)$ be the
binary string of length $2m+1$ whose first $2m$ entries are $C_m(x, y)$ and whose entry at
position $2m$ is $b$. Let $Z = C_n(U, V)$, and write $Z_{<l} = (Z_0, \dots, Z_{l-1})$,
$U_{<i} = (U_0, \dots, U_{i-1})$ and $V_{<i} = (V_0, \dots, V_{i-1})$ (empty when $l = 0$ or
$i = 0$). Then the law of $(Z_{<2i}, Z_{2i})$ is the image of the law of
$((U_{<i}, V_{<i}), U_i \oplus V_i)$ under $(h, c) \mapsto (C_i(h), c)$, and the law of
$(Z_{<2i+1}, Z_{2i+1})$ is the image of the law of $(((U_{<i}, V_{<i}), U_i \oplus V_i), V_i)$
under $(g, c) \mapsto (E_i(g), c)$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Lemma 16.5.8 and Proposition 16.5.6(5)–(6), pp. 329–330
(pushforward form); the source states them for the variables of the polar transform of
independent, identically distributed Bernoulli bits (§16.5.1, p. 326), not for an arbitrary law
of the pair $(U, V)$. -/
theorem sibling_joint_laws {n : ℕ} (P : PMF ((Fin n → Bool) × (Fin n → Bool))) (i : Fin n) :
    let Z := P.map (completedEquiv n)
    (Z.map fun z ↦ ((fun a : Fin (i.val * 2) ↦ z (a.castLE (by omega))),
        z (finProdFinEquiv (i, 0)))) = (P.map fun w ↦ (oldHistories i w, w.1 i ^^ w.2 i)).map
          ((completedEquiv i.val).prodCongr (Equiv.refl Bool)) ∧
    (Z.map fun z ↦ ((fun a : Fin (i.val * 2 + 1) ↦ z (a.castLE (by omega))),
        z (finProdFinEquiv (i, 1)))) =
        (P.map fun w ↦ ((oldHistories i w, w.1 i ^^ w.2 i), w.2 i)).map
          ((extendedEquiv i.val).prodCongr (Equiv.refl Bool)) := by
  dsimp only
  simp only [PMF.map_comp, Function.comp_def]
  constructor
  · exact congrArg (fun f ↦ P.map f) (funext fun w ↦ Prod.ext (recode_prefixes i w).1
      (slot_values i w).1)
  · exact congrArg (fun f ↦ P.map f) (funext fun w ↦ Prod.ext (recode_prefixes i w).2
      (slot_values i w).2)

private lemma relabel {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (q : PMF (A × C))
    (e : A ≃ B) : finiteConditionalEntropy (q.map (e.prodCongr (Equiv.refl C))) =
      finiteConditionalEntropy q := by
  let E := e.prodCongr (Equiv.refl C)
  have h := shannonEntropy_eq_add_finiteConditionalEntropy (q.map E)
  have hfst : (q.map E).map Prod.fst = (q.map Prod.fst).map e := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [shannonEntropy_map_equiv, hfst, shannonEntropy_map_equiv] at h
  linarith [shannonEntropy_eq_add_finiteConditionalEntropy q]

/-- **Conditional entropies at the XOR and retained slots.**
Let $n$ be a natural number, let $P$ be any probability law of a pair $(U, V)$ of binary strings
$U = (U_0, \dots, U_{n-1})$ and $V = (V_0, \dots, V_{n-1})$, and let $0 \le i < n$; write $\oplus$
for exclusive or. Let $Z = (Z_0, \dots, Z_{2n-1})$ be the binary string with
$Z_{2j} = U_j \oplus V_j$ and $Z_{2j+1} = V_j$ for $0 \le j < n$, and write
$Z_{<l} = (Z_0, \dots, Z_{l-1})$, $U_{<i} = (U_0, \dots, U_{i-1})$ and
$V_{<i} = (V_0, \dots, V_{i-1})$ (empty when $l = 0$ or $i = 0$). Write $H(Y \mid X)$ for the
conditional entropy in bits of $Y$ given $X$ when $(U, V)$ has law $P$. Then

$$H(Z_{2i} \mid Z_{<2i}) = H(U_i \oplus V_i \mid (U_{<i}, V_{<i}))$$

and

$$H(Z_{2i+1} \mid Z_{<2i+1}) = H(V_i \mid ((U_{<i}, V_{<i}), U_i \oplus V_i)).$$

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.5.2, Proposition 16.5.6(5)–(6), second equalities, and Lemma
16.5.8, pp. 329–330; the source states them for the variables of the polar transform of
independent, identically distributed Bernoulli bits (§16.5.1, p. 326), not for an arbitrary joint
law of the pair $(U, V)$. -/
theorem sibling_conditional_entropies {n : ℕ} (P : PMF ((Fin n → Bool) × (Fin n → Bool)))
    (i : Fin n) :
    let Z := P.map (completedEquiv n)
    finiteConditionalEntropy (Z.map fun z ↦
        ((fun a : Fin (i.val * 2) ↦ z (a.castLE (by omega))), z (finProdFinEquiv (i, 0)))) =
      finiteConditionalEntropy (P.map fun w ↦ (oldHistories i w, w.1 i ^^ w.2 i)) ∧
    finiteConditionalEntropy (Z.map fun z ↦
        ((fun a : Fin (i.val * 2 + 1) ↦ z (a.castLE (by omega))), z (finProdFinEquiv (i, 1)))) =
      finiteConditionalEntropy (P.map fun w ↦ ((oldHistories i w, w.1 i ^^ w.2 i), w.2 i)) := by
  dsimp only
  obtain ⟨h₀, h₁⟩ := sibling_joint_laws P i
  rw [h₀, h₁, relabel, relabel]
  exact ⟨rfl, rfl⟩

end InformationTheory.PolarSibling
