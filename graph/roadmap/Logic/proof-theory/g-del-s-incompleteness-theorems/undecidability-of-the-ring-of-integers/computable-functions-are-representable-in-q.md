# Computable functions are representable in Q

Use [Robinson's arithmetic $\mathbf Q$ with a defined order symbol](q-with-order.md) in $\mathcal L_A=\{0,{}',+,\times,<\}$, with $\overline n$ the numeral for $n\in\mathbb N$. A computable function here is a total recursive function. Equivalently, it is general recursive: it belongs to the smallest class containing zero, successor and the projections and closed under composition, primitive recursion and regular minimization. The last operation takes $g(x,\vec z)$ to the least $x$ with $g(x,\vec z)=0$, provided such an $x$ exists for every $\vec z$.

**Theorem.** For every integer $k\ge 1$, every computable function $f:\mathbb N^k\to\mathbb N$ is [representable](../../../model-theory/undecidable-theories/essentially-undecidable-theories/robinson-s-theory-r/function-represented-in-a-theory.md) in $\mathbf Q$. There is one $\mathcal L_A$-formula $F$ with free variables among the distinct variables $x_1,\ldots,x_k,y$ such that for every $n_1,\ldots,n_k,m\in\mathbb N$ with $f(n_1,\ldots,n_k)=m$,

$$
\mathbf Q\vdash \forall y\,\bigl(F(\overline{n_1},\ldots,\overline{n_k},y)\leftrightarrow y=\overline m\bigr).
$$

Here $\vdash$ denotes [provability](../../../first-order-logic/first-order-natural-deduction/provable.md) and the input numerals replace the free occurrences of $x_1,\ldots,x_k$.

## Depends on

- [Robinson's arithmetic Q with a defined order symbol](q-with-order.md)
- [Function represented in a theory](../../../model-theory/undecidable-theories/essentially-undecidable-theories/robinson-s-theory-r/function-represented-in-a-theory.md)
- [Provability from a set of formulas](../../../first-order-logic/first-order-natural-deduction/provable.md)

## Proof depends on

- [Q proves the inequality of distinct numerals](q-distinguishes-numerals.md)
- [Decoding the arithmetic code of a finite sequence](../../recovering-a-finite-sequence-with-the-beta-funct/decoding-the-arithmetic-code-of-a-finite-sequenc.md)

## Expansion

Add pages for representability of zero, successor, the projections, addition, multiplication and the characteristic function of equality, and for closure of representability under composition and regular minimization. The reduction of primitive recursion to those operations needs a separate step. For that step, the finite-sequence decoding lemma supplies the recovery property of $\beta$; one also needs to construct the decoder from the six kinds of basic functions by composition and regular minimization alone. The linked decoder uses a different pairing function from the text's.

## Sources

- The Open Logic Project, *The Open Logic Text*, release `17052d6` (2026), CC BY 4.0: [general recursive functions](https://github.com/OpenLogicProject/OpenLogic/blob/17052d6/content/computability/recursive-functions/general-recursive-functions.tex#L12-L39), lines 12–39; [definition `defn:representable-fn` and equivalent form](https://github.com/OpenLogicProject/OpenLogic/blob/17052d6/content/incompleteness/representability-in-q/introduction.tex#L74-L89), lines 74–89; [theorem on computable functions and proof](https://github.com/OpenLogicProject/OpenLogic/blob/17052d6/content/incompleteness/representability-in-q/comp-representable.tex#L12-L38), lines 12–38.
- The same release, `content/incompleteness/representability-in-q/`: [lemma `lem:beta`](https://github.com/OpenLogicProject/OpenLogic/blob/17052d6/content/incompleteness/representability-in-q/beta-function.tex#L22-L28), lines 22–28, and its pairing and decoder, lines 124–149; [lemma `lem:prim-rec`](https://github.com/OpenLogicProject/OpenLogic/blob/17052d6/content/incompleteness/representability-in-q/prim-rec.tex#L12-L45), lines 12–45.
- For the alternative decoder: Mathlib, [`Nat.pair` and `Nat.unpair`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Pairing.lean#L35-L45), lines 35–45; [`Nat.beta` and `Nat.beta_unbeta_coe`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Godel/GodelBetaFunction.lean#L89-L107), lines 89–107.
