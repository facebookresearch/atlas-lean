# The simpler Hilbert's tenth problem SHTP

The simpler Hilbert's tenth problem SHTP asks whether a finite system of equations, each of the form $u = 1$, $u = v + w$ or $u = v \cdot w$ in pairwise distinct variables, has a solution in the natural numbers.

Let $\mathrm{Var}$ be a countably infinite set of variables and $\mathbb N = \{0, 1, 2, \dots\}$. An *input* of SHTP is a finite system $\varepsilon$ of equations $\varepsilon_1, \dots, \varepsilon_n$, its *entries*, each of one of the forms

1. $u_i = 1$,
2. $u_i = v_i + w_i$,
3. $u_i = v_i \cdot w_i$,

where $u_i, v_i, w_i \in \mathrm{Var}$ are pairwise distinct. Write $\mathrm{Var}(\varepsilon)$ for the set of variables occurring in $\varepsilon$ and $|\varepsilon| = n$ for its number of entries. A *solution* of $\varepsilon$ over $\mathbb N$ is a map $S : \mathrm{Var}(\varepsilon) \to \mathbb N$ such that every entry holds when each variable $u$ is replaced by $S(u)$. SHTP asks, for an input $\varepsilon$, whether $\varepsilon$ has a solution over $\mathbb N$.

The page assumes that $\mathrm{Var} = \{z_0, z_1, z_2, \dots\}$ and that inputs are coded by natural numbers through a coding computable in both directions: the code of an input is computable from the input, and from a number one can compute whether it codes an input and, if it does, the input.

## Remarks

The definition is Definition 2 of the source (Section 3.1, p. 36:6), where the variables are taken from a countably infinite set Var, with its notation $\mathrm{Var}(\varepsilon)$ for the set of variables occurring in $\varepsilon$ and $|\varepsilon|$ for the number of its entries (p. 36:6). The source introduces the problem after recalling Hilbert's tenth problem, which asks for solutions over $\mathbb N$ of a diophantine equation, that is, of a polynomial equation with integer coefficients, and it calls the solvability problem for its restricted systems SHTP, the simpler Hilbert's tenth problem (p. 36:6). The source fixes no set of variables and no coding; the page adds them, and reads a system as finite, as its number of entries $|\varepsilon|$ indicates.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 3.1, Definition 2 and the paragraph before it, and Section 3.1.2, p. 36:6.
