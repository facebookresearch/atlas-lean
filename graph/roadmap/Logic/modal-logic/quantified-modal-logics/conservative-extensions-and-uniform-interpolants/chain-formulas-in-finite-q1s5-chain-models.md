# Chain formulas in the finite chain models of Q¹S5

Formulas, constant-domain models and truth are as on the page [One-variable first-order modal logics Q¹K and Q¹S5](../one-variable-first-order-modal-logics-q1k-and.md). Let $a$, $p_1$ and $p_2$ be pairwise distinct predicate symbols, and let $\Diamond\chi_0, \Diamond\chi_1, \dots$ be the chain formulas in $p_1$ and $p_2$ of the page [Chain formulas entailed by a ∧ φ₀ in Q¹S5](chain-formulas-entailed-by-a-and-phi-0-in-q1s5.md).

For an integer $r > 0$, the *finite chain model* $\mathfrak M_r = (W_r, R_r, D_r, I_r)$ has $W_r = D_r = \{0, \dots, r-1\}$ and $R_r = W_r \times W_r$, and its predicate symbols are true at the following pairs $(w, d)$ of a world $w$ and an element $d$, and at no others:

- $a$ at $(0, 0)$;
- $p_1$ at $(k, k-1)$ for $0 < k < r$;
- $p_2$ at $(k, k)$ for $0 < k < r$.

Then, for every $r > 0$, $\mathfrak M_r, 0, 0 \models \Diamond\chi_s$ for every $s$ with $0 \le s < r$, and $\mathfrak M_r, 0, 0 \not\models \Diamond\chi_r$.

## Depends on

- [One-variable first-order modal logics Q¹K and Q¹S5](../one-variable-first-order-modal-logics-q1k-and.md)
- [Chain formulas entailed by a ∧ φ₀ in Q¹S5](chain-formulas-entailed-by-a-and-phi-0-in-q1s5.md), for the chain formulas

## Proof depends on

None.

## Sources

- Agi Kurucz, Frank Wolter and Michael Zakharyaschev, "Deciding the existence of interpolants and definitions in first-order modal logic", *Logical Methods in Computer Science* 21(4):6, 2025, doi:10.46298/lmcs-21(4:6)2025; read as [arXiv:2303.04598v4](https://arxiv.org/abs/2303.04598v4), the version the journal published, which carries its header and page numbers 6:1–6:51: Section 5, p. 6:28 (Example 5.4 and its proof).
