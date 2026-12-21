# NP-hardness under Levin reductions

A language taken with a fixed witness relation
$R \subseteq \{0,1\}^* \times \{0,1\}^*$, that is, the language
$L(R) = \{x : \exists w,\ (x, w) \in R\}$ with the relation $R$, is NP-hard under Levin reductions
when SAT, with its canonical relation $R_{\mathrm{SAT}} = \{(\phi, v) : \phi[v] = 1\}$,
Levin-reduces to it: some triple $(f, g, h)$ of polynomial-time computable functions is a Levin
reduction from $R_{\mathrm{SAT}}$ to $R$.

Formulas and assignments are written as bitstrings as the verifier that puts SAT in NP reads them:
$(x, v) \in R_{\mathrm{SAT}}$ exactly when $x$ is the length-prefixed binary code of a CNF formula
$\phi$, with variable indices written in binary, and every clause of $\phi$ has a literal $(i, b)$,
with variable $i$ and polarity $b$, such that $v_\phi(i) = b$. Here $v_\phi(i)$ is the bit of $v$ at
the first position at which $i$ occurs in the list of the variables of the literals of $\phi$,
taken clause by clause and in order, and is false if $v$ has no bit at that position.

## Sources

- Noam Mazor and Rafael Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia", *39th Computational Complexity Conference (CCC 2024)*, LIPIcs, 2024, https://doi.org/10.4230/LIPIcs.CCC.2024.36 (Section 2.4, after Remark 8, with Levin reductions as in Definition 7). The source writes an assignment to a formula over $n$ variables as $v \in \{0,1\}^n$, one bit per variable (Section 2.1), and fixes no bitstring code of formulas; reading $v$ one bit per literal occurrence, as the verifier does, is the choice made here.
