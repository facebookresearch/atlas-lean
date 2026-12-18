# Fischer–Rabin lower bound for real addition

Let $\mathrm{Th}(\mathbb R, +)$ be the set of sentences in the language with $+$ and $=$ that are true in the real numbers under addition. Sentences use a fixed binary prefix code: terms have tags $00$ for variables and $11$ for addition, and formulas have tags $00$, $01$, $10$, $11$ for falsity, equality, implication, and universal quantification, respectively. A variable with index $i$ in a context of size $m$ is encoded by its tag followed by the binary digits of $m-1-i$, preceded by their length in unary and a zero separator; these are innermost-first de Bruijn indices. Sentence length counts the bits of this code.

There is a single real constant $d > 0$ such that for every decision procedure for $\mathrm{Th}(\mathbb R, +)$, deterministic or nondeterministic, as in the [Fischer–Rabin lower bound for Presburger arithmetic](fischer-rabin-lower-bound-for-presburger-arithmetic.md), there is a natural $n_0$, which may depend on the procedure, such that for every natural $n > n_0$ some sentence of exactly binary length $n$ requires more than $2^{dn}$ computation steps of the procedure. The procedures are single-tape Turing machines with binary input and tape symbols $0$, $1$, and blank. A deterministic decision procedure halts on every binary input and accepts exactly the valid codes of true sentences. For a nondeterministic decision procedure, an accepting halted computation exists exactly for the valid codes of true sentences. In the deterministic case, the hard sentence has a natural $k > 2^{dn}$ such that the computation still has a next step after $k$ steps. In the nondeterministic case, the hard sentence is true and has a natural $k > 2^{dn}$ such that no accepting computation halts at any step $j \le k$.

The cited result motivates this formulation; no comparison of encodings is asserted.

## Remarks

The source's claims beyond the statement above. Fischer and Rabin (abstract): "There is a fixed constant $c > 0$ such that for every (nondeterministic) decision procedure for determining the truth of sentences of real addition and for all sufficiently large $n$, there is a sentence of length $n$ for which the decision procedure runs for more than $2^{cn}$ steps."

## Sources

- M. J. Fischer and M. O. Rabin, "Super-exponential complexity of Presburger arithmetic", *Complexity of Computation*, SIAM-AMS Proceedings 7:27–41, 1974; reprinted in B. F. Caviness et al. (eds.), *Quantifier Elimination and Cylindrical Algebraic Decomposition*, Springer, Vienna, 1998, pp. 122–135, doi:[10.1007/978-3-7091-9459-1_5](https://doi.org/10.1007/978-3-7091-9459-1_5) (abstract).
