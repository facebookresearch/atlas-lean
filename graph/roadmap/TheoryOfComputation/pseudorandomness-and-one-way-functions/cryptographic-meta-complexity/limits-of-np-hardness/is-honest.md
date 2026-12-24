# Honest reductions

A function $f : \{0,1\}^* \to \{0,1\}^*$, such as the instance map of a
Levin reduction $(f, g, h)$, is honest when there is a real number $\delta > 0$ with
$|f(x)| \ge |x|^{\delta}$ for all bitstrings $x$ of large enough length: there are $\delta > 0$ and
$N \in \mathbb{N}$ such that $|f(x)| \ge |x|^{\delta}$ for every bitstring $x$ with $|x| \ge N$.
A Levin reduction is honest when its instance map is.

## Sources

- Noam Mazor and Rafael Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia", *39th Computational Complexity Conference (CCC 2024)*, LIPIcs, 2024, https://doi.org/10.4230/LIPIcs.CCC.2024.36 (Section 2.4, after Remark 8).
