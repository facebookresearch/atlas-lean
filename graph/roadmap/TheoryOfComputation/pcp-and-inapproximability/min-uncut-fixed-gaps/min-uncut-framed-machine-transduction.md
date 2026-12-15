# Finite-stack transduction of framed Min-UnCut inputs and outputs with fixed-$K$ bounds

A map from pairs $(K, \varphi)$ to Min-UnCut instances is transduced by a finite-stack machine when a machine with finite stack alphabets turns the framed code of $(K, \varphi)$ into the framed code of the instance, within time and output size bounded, for each fixed $K$, by a polynomial in the bit length of the formula alone.

**Codes.** The *input code* of a pair $(K, \varphi)$ of a natural number and a [three-slot CNF formula](min-uncut-three-slot-cnf-and-framed-code.md) is $\operatorname{nm}(K)$ followed by $\operatorname{bits}(\varphi)$. The *output code* of a [Min-UnCut instance](min-uncut-explicit-simple-graph-instances.md) $(n, A, k)$ is $\operatorname{nm}(n)$, followed by the full row-major table, that is the $n^2$ bits $A(0,0), A(0,1), \dots, A(0,n-1), A(1,0), \dots, A(n-1,n-1)$, followed by $\operatorname{nm}(k)$.

**Transduction with fixed-$K$ bounds.** A map $R$ from pairs $(K, \varphi)$ to instances is *transduced with fixed-$K$ bounds* if there are

- a finite-alphabet machine $M$ of the kind of [Finite-alphabet TM2 with binary input and output](../../turing-machines/multi-tape-and-multi-stack/finite-alphabet-tm2-binary-abi.md): finitely many stacks, every stack alphabet finite, and the alphabets of the designated input and output stacks in bijection with $\{0, 1\}$;
- for each natural number $K$, polynomials $p_K$ and $q_K$ with natural coefficients,

such that for every $K$ and every formula $\varphi$, started with the input code of $(K, \varphi)$ on its input stack and all other stacks empty, $M$ halts, in the exact sense of that page, with exactly the output code of $R(K, \varphi)$ on its output stack and all other stacks empty, after at most $p_K(\ell)$ steps, and the vertex count of $R(K, \varphi)$ plus the length of its output code is at most $q_K(\ell)$, where $\ell = |\operatorname{bits}(\varphi)|$ is the length of the framed code of the formula alone.

The number $K$ is part of the input, but it does not enter the length $\ell$ in which the bounds are polynomial. The polynomials may depend arbitrarily on $K$: nothing asserts a polynomial bound that is uniform in the bit length of $K$, or in the joint input length. The input and output codes are those of well-typed pairs and instances; nothing is required of $M$ on other words.

## Depends on

- [Three-slot CNF formulas and their framed binary code for Min-UnCut inputs](min-uncut-three-slot-cnf-and-framed-code.md)
- [Min-UnCut instances on explicit simple graphs](min-uncut-explicit-simple-graph-instances.md)
- [Finite-alphabet TM2 with binary input and output](../../turing-machines/multi-tape-and-multi-stack/finite-alphabet-tm2-binary-abi.md)

## Sources

- Formal development in the openai/math repository at commit 3344da59: the function `Output.bits`, and the fields `machine`, `finiteAlphabet`, `time`, `runtime`, `size` and `output_size` of the structure `MinUncut.Reduction`, in the challenge file [lean/ComparatorChallenges/MinUncut.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MinUncut.lean#L85-L121).
- [FinTM2, binary alphabet bijections, initialization, exact halt and the step bound](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/TuringMachine/Computable.lean#L46-L174)
