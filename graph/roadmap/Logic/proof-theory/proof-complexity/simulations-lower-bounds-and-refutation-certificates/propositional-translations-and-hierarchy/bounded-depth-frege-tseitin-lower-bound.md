# Bounded-depth Frege lower bounds for Tseitin contradictions

Small-depth Frege refutations of Tseitin contradictions require size $\exp(\Omega((\log n)^2 / d^2))$ on $3$-regular expander graphs (Pitassi–Rossman–Servedio–Tan) and $\exp(\Omega(n^{1/(58(d+1))}))$ on the odd $n \times n$ torus under Håstad's $\{\bigvee, \neg\}$-alternation depth measure (Theorem 6.5), forcing depth $\Omega(\log n / \log \log n)$ for polynomial-size proofs.

Let $\mathrm{Tseitin}(G, f)$ denote the unsatisfiable Tseitin contradiction on a finite undirected graph $G = (V, E)$ with odd total vertex charge.

**Theorem (Pitassi–Rossman–Servedio–Tan; Håstad).**

1. *3-regular expanders in $d$-$\mathrm{LK}$ (Pitassi–Rossman–Servedio–Tan 2016; stated in Håstad 2020, Section 1, author's copy p. 2, and Buss–Nordström 2021, Section 7.10):* On suitable $3$-regular expander graphs $G$ on $n$ vertices, every $d$-$\mathrm{LK}$ refutation (where depth counts levels of unbounded fan-in $\bigwedge$ and $\bigvee$ in $\mathrm{LK}$) of $\mathrm{Tseitin}(G, f)$ requires size $\exp(\Omega((\log n)^2 / d^2))$, so any polynomial-size bounded-depth $\mathrm{LK}$ refutation requires depth $\Omega(\sqrt{\log n})$. (For fixed small $d$, Håstad, Section 1, author's copy p. 2, also notes earlier bounds of the form $\exp(n^{c^{-d}})$.)
2. *Odd $n \times n$ torus (Håstad 2020, Section 2, author's copy p. 5, Theorem 6.5, and Section 1):* Formulate refutations over the basis $\{\bigvee, \neg\}$ (simulating $\bigwedge F_i$ as $\neg \bigvee \neg F_i$) and define the *depth* of a formula as the **number of alternations of $\bigvee$ and $\neg$** (note that this differs from the AND/OR alternation-plus-one convention of [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md), which ignores negations). Under this $\{\bigvee, \neg\}$-alternation depth measure, on the $n \times n$ torus $G_n$ with $n$ odd and every vertex charge equal to $1$, for all sufficiently large $n$ and every depth $d \le \log n / (59 \log \log n)$, every depth-$d$ Frege refutation of the Tseitin contradiction on $G_n$ requires size

    $$
    \exp\Bigl(\Omega\bigl(n^{1 / (58(d+1))}\bigr)\Bigr).
    $$

    In particular (Section 1), any polynomial-size Frege refutation of the Tseitin contradiction on $G_n$ requires depth $\Omega(\log n / \log \log n)$.

## Depends on

- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)

## Proof depends on

- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)

## Sources

- J. Håstad, "On small-depth Frege proofs for Tseitin for grids", *Journal of the ACM* 68(1):1–31, 2020, [doi:10.1145/3425606](https://doi.org/10.1145/3425606), author's copy [https://people.kth.se/~johanh/jhgridfull.pdf](https://people.kth.se/~johanh/jhgridfull.pdf) (Section 1, author's copy p. 2: summary of Pitassi–Rossman–Servedio–Tan expander bound and $\Omega(\log n / \log \log n)$ depth bound; Section 2, author's copy p. 5: odd $n \times n$ torus with unit charges and $\{\bigvee, \neg\}$-alternation depth measure; Theorem 6.5: $\exp(\Omega(n^{1/(58(d+1))}))$ size bound for $d \le \log n / (59 \log \log n)$ and sufficiently large $n$).
- S. R. Buss and J. Nordström, "Proof complexity and SAT solving", in *Handbook of Satisfiability* (2nd ed.), IOS Press, 2021, pp. 233–350, [doi:10.3233/FAIA200990](https://doi.org/10.3233/FAIA200990), author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/ProofComplexitySAT/FinalGalleys.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/ProofComplexitySAT/FinalGalleys.pdf) (Section 7.10: Pitassi–Rossman–Servedio–Tan $3$-regular expander $\exp(\Omega((\log n)^2/d^2))$ and $\Omega(\sqrt{\log n})$ depth bounds, and Håstad grid lower bound).
