# Satisfiability of LTL × S4u

The spatio-temporal logic LTL × S4u combines linear temporal logic over the natural numbers with the topological logic S4u and applies the temporal operators to spatial terms as well as to formulas. Its satisfiability problem is Σ¹₁-complete, although both components are PSPACE-complete on their own, and its fragment with only "always" and "eventually" in the future is undecidable over finite flows of time and under the finite state assumption.

- [Satisfiability of LTL × S4u formulas over the natural numbers is Σ¹₁-complete](ltl-x-s4u-satisfiability-is-sigma-1-1-complete.md)
- [The recurrent tiling problem reduces to satisfiability of LTL × S4u formulas over the natural numbers](recurrent-tiling-reduces-to-ltl-x-s4u-satisfiability.md)
- [Satisfiability of LTL□ × S4u is undecidable over finite flows of time and under the finite state assumption](ltl-box-x-s4u-satisfiability-is-undecidable.md)

The Σ¹₁ lower bound reduces the [recurrent tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/recurrent-tiling-problem.md), with spatial terms that are not restricted to connected sets. For the full language PTL × S4u with past operators, the journal paper below states that satisfiability in tt-models based on (ℕ, <) or (ℤ, <) is undecidable (its Theorem 3.3), and that it stays undecidable over arbitrary finite flows of time and, over (ℕ, <) or (ℤ, <), under the finite state assumption (its Theorem 3.5); both are corollaries of its Theorem 3.6 on the fragment [PTL∘S4u](../ptl-next-and-box-fragments-of-ptl-x-s4u.md). Restricting the spatial variables to regular closed sets (regions), together with limits on how spatial and temporal operators interact, yields the decidable spatio-temporal logics of the same papers.

## Sources

D. Gabelaia, R. Kontchakov, A. Kurucz, F. Wolter and M. Zakharyaschev, "Combining spatial and temporal logics: expressiveness vs. complexity", *Journal of Artificial Intelligence Research* 23:167–243, 2005, [doi:10.1613/jair.1537](https://doi.org/10.1613/jair.1537); read in the [authors' copy](https://kuag19.github.io/homepage/gkkwz.pdf), which carries the journal's page numbers: Section 3.2, pp. 184–188 (Theorems 3.3, 3.5, 3.6 and 3.7), Section 3.3, p. 188 (regions), and Appendix B, p. 200 (Theorems 3.3 and 3.5 as corollaries of Theorem 3.6).

R. Kontchakov, A. Kurucz, F. Wolter and M. Zakharyaschev, "Spatial logic + temporal logic = ?", in M. Aiello, I. Pratt-Hartmann and J. van Benthem (eds.), *Handbook of Spatial Logics*, Springer, 2007, pp. 497–564, [doi:10.1007/978-1-4020-5587-4_9](https://doi.org/10.1007/978-1-4020-5587-4_9); read in the [authors' copy](https://kuag19.github.io/homepage/st.pdf), whose section and theorem numbers and pages are used: Section 6.1, pp. 39–44 (Theorems 1.20 and 1.21, the remark on the proof of Theorem 1.20, and the decidable combinations with regions).
