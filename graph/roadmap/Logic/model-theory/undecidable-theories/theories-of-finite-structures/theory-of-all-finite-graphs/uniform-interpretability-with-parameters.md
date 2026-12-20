# Semantic embedding and uniform interpretability with parameters

**Constant expansions.** Let $K$ be a class of nonempty structures in a first-order language $\mathcal{L}$, and let $c_1, \dots, c_p$ ($p \geq 0$) be constant symbols not in $\mathcal{L}$. The expansion $K(c_1, \dots, c_p)$ is the class of all structures in $\mathcal{L} \cup \{c_1, \dots, c_p\}$ obtained by taking a member $\mathbf{B} \in K$ and assigning arbitrary elements of $\mathbf{B}$ to $c_1, \dots, c_p$ (for $p = 0$, $K() = K$).

**Semantic embedding of binary relational structures.** Let $\mathbf{A} = \langle A, r \rangle$ be a nonempty structure with one binary relation $r$, and let $\mathbf{B}$ be a nonempty structure in a first-order language $\mathcal{L}$ with equality. Then $\mathbf{A}$ is *semantically embeddable* in $\mathbf{B}$, written $\mathbf{A} \xrightarrow{\mathrm{sem}} \mathbf{B}$, if for some dimension $n \geq 1$ there exist $\mathcal{L}$-formulas

$$
\Delta(x_1, \dots, x_n), \qquad
\Phi_r(x_1, \dots, x_n; y_1, \dots, y_n), \qquad
\mathrm{Eq}(x_1, \dots, x_n; y_1, \dots, y_n)
$$

such that, setting $D = \{\bar{b} \in B^n : \mathbf{B} \models \Delta(\bar{b})\}$, $r^D = \{(\bar{b}, \bar{c}) \in D \times D : \mathbf{B} \models \Phi_r(\bar{b}, \bar{c})\}$ and ${\equiv} = \{(\bar{b}, \bar{c}) \in D \times D : \mathbf{B} \models \mathrm{Eq}(\bar{b}, \bar{c})\}$, the relation $\equiv$ is an equivalence relation on $D$ and

$$
\langle A, r \rangle \cong \langle D, r^D \rangle / {\equiv},
$$

where $r^D / {\equiv} = \{(\bar{b}/{\equiv}, \bar{c}/{\equiv}) \in (D/{\equiv})^2 : r^D \cap (\bar{b}/{\equiv} \times \bar{c}/{\equiv}) \neq \varnothing\}$. A class $H$ of binary relational structures is *semantically embeddable* in a class $K$ of $\mathcal{L}$-structures, written $H \xrightarrow{\mathrm{sem}} K$, if a single triple $(\Delta, \Phi_r, \mathrm{Eq})$ gives a semantic embedding of every $\mathbf{A} \in H$ into some $\mathbf{B} \in K$; allowing $p \geq 0$ parameters means $H \xrightarrow{\mathrm{sem}} K(c_1, \dots, c_p)$.

**Uniform interpretability with parameters.** More generally, let $\mathcal{L}_0$ and $\mathcal{L}_1$ be finite first-order languages with equality. An *unnested atomic $\mathcal{L}_0$-formula* is an atomic formula of one of the forms $x_i = x_j$, $x_i = c$ ($c$ a constant symbol of $\mathcal{L}_0$), $f(x_{i_1}, \dots, x_{i_k}) = x_j$ ($f$ a $k$-ary function symbol), or $R(x_{i_1}, \dots, x_{i_k})$ ($R$ a $k$-ary relation symbol). A class $\mathcal{K}_0$ of nonempty $\mathcal{L}_0$-structures is *uniformly interpretable* in a class $\mathcal{K}_1$ of nonempty $\mathcal{L}_1$-structures if for some $n \geq 1$ there exist an $\mathcal{L}_1$-formula $\delta(x_1, \dots, x_n)$ and, for every unnested atomic $\mathcal{L}_0$-formula $\phi(y_1, \dots, y_m)$, an $\mathcal{L}_1$-formula $\phi'(\bar{x}_1, \dots, \bar{x}_m)$ in disjoint $n$-tuples of variables, such that for every $B \in \mathcal{K}_0$ there exist $A \in \mathcal{K}_1$ and a surjective map $f_{AB} : \delta(A^n) \to B$ satisfying, for all unnested atomic $\mathcal{L}_0$-formulas $\phi$ and all $\bar{a}_1, \dots, \bar{a}_m \in \delta(A^n)$,

$$
B \models \phi(f_{AB}(\bar{a}_1), \dots, f_{AB}(\bar{a}_m)) \iff A \models \phi'(\bar{a}_1, \dots, \bar{a}_m).
$$

Here $(=)'$ defines the kernel equivalence relation of $f_{AB}$ on $\delta(A^n)$ (a definable factor relation). The class $\mathcal{K}_0$ is *uniformly interpretable with parameters* in $\mathcal{K}_1$ if for some $p \geq 0$ new constant symbols $c_1, \dots, c_p$ it is uniformly interpretable in $\mathcal{K}_1(c_1, \dots, c_p)$.

## Remarks

The source's claims beyond the statement above. Burris and Sankappanavar define $K(c_1, \dots, c_n)$ in Definition 5.4 (p. 238), and semantic embedding in Definition 5.17 (pp. 244–245) for binary structures only, remarking just before it (p. 244) that the formulation for other structures is analogous. Tyrrell gives Definitions A.1, A.2 and A.6 (pp. 108–110 of his thesis) and Definitions 2.1 and 2.2 (p. 2 of arXiv:2212.12918v2), attributing Definitions A.1 and A.2 to W. Hodges, *Model Theory*, Cambridge University Press, 1993, pp. 58 and 212 (not read; unverified), and noting that uniform interpretability with parameters is Ershov's relative elementary definability in Yu. L. Ershov, *Decision Problems and Constructivizable Models* (Russian), Nauka, Moscow, 1980, pp. 271–272 (not read; unverified). Willard (Section 1, p. 1) uses uniform interpretation with parameters and definable factor relations as defined by S. Burris and R. McKenzie, *Decidability and Boolean representations*, Mem. Amer. Math. Soc. 246, 1981 (not read; unverified), and R. McKenzie and M. Valeriote, *The Structure of Decidable Locally Finite Varieties*, Birkhäuser, 1989 (not read; unverified); this page gives Tyrrell's form of the notion and does not claim that the two agree.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics 78, Springer-Verlag, 1981; read in the authors' open-access Millennium Edition (2012 update) at <https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf>: Chapter V, §5, Definition 5.4 (p. 238) and Definition 5.17 (pp. 244–245).
- B. Tyrrell, *Undecidability in some Field Theories*, Ph.D. thesis, University of Oxford, 2023, <https://ora.ox.ac.uk/objects/uuid:3f8d7c47-a54a-4f27-b156-d1116b11b92f/files/d02870w51w>: Appendix A, Section A.1, Definitions A.1, A.2 and A.6, pp. 108–110.
- B. Tyrrell, "Finite undecidability in PAC and PRC fields", *Annals of Pure and Applied Logic* 175(10):103465, 2024, doi:10.1016/j.apal.2024.103465; read as [arXiv:2212.12918v2](https://arxiv.org/abs/2212.12918v2): Section 2, Definitions 2.1 and 2.2, p. 2.
- R. Willard, "Hereditary undecidability of some theories of finite structures", *Journal of Symbolic Logic* 59(4):1254–1262, 1994, doi:10.2307/2275703; read in the author's open-access copy at <https://math.uwaterloo.ca/~rdwillar/documents/Publications/graphs.pdf>: Section 1, p. 1.
