# Cutoffs for parameterized token rings

For an implementation that passes the token fairly, a parameterized token ring satisfies an indexed LTL∖X specification of one of four simple forms in rings of every size as soon as it satisfies it in the rings of size at most $2$, $3$, $4$ or $5$, depending on the form (Emerson and Namjoshi).

Take the [token rings, implementations and parameterized specifications](token-rings-and-isomorphic-and-parameterized-rea.md) of the linked page. For a parameterized token ring $\Pi_R$, a process implementation $\mathcal{T}$ and $n \ge 1$, write $\Pi_R(n), \mathcal{T} \models \psi$ when the ring $\Pi_R(n)$ with $\mathcal{T}$ at each of the system processes $1, \dots, n$ satisfies $\psi$, and $\Pi_R, \mathcal{T} \models \forall \bar\imath.\ \varphi$ when $\Pi_R(n), \mathcal{T} \models \forall \bar\imath.\ \varphi$ for every $n \ge 1$. For a sequence $\bar t$ of index variables and terms in arithmetic modulo the ring size, $\varphi(\bar t)$ denotes a formula of [LTL](../../../Logic/temporal-logic/linear-temporal-logic/formula.md) without the next-time operator (LTL$\setminus$X) that refers only to system variables indexed by the terms of $\bar t$. The implementation $\mathcal{T}$ *ensures fair token passing* if, in every ring, along every run in which every system process is scheduled infinitely often, a process that holds the token eventually passes it on; Jacobs and Bloem make this explicit by adding to specifications the formula $\forall i.\ (\forall j.\ \mathsf{G}\,\mathsf{F}\,s_j) \to \mathsf{G}(\mathit{tok}_i \to \mathsf{F}\,\mathit{send}_i)$, whose premise is fair scheduling and where $\mathit{tok}_i$ means that process $i$ holds the token.

**Theorem (Emerson and Namjoshi).** Let $\Pi_R$ be a parameterized token ring and $\mathcal{T}$ an implementation of its isomorphic system processes that ensures fair token passing.

1. If the specification is $\forall i.\ \varphi(i)$, then $\Pi_R, \mathcal{T} \models \forall i.\ \varphi(i)$ if and only if $\Pi_R(k), \mathcal{T} \models \bigwedge_{1 \le i \le k} \varphi(i)$ for $1 \le k \le 2$.
2. If the specification is $\forall i.\ \varphi(i, i+1)$, then $\Pi_R, \mathcal{T} \models \forall i.\ \varphi(i, i+1)$ if and only if $\Pi_R(k), \mathcal{T} \models \bigwedge_{1 \le i \le k} \varphi(i, i+1)$ for $1 \le k \le 3$.
3. If the specification is $\forall i \neq j.\ \varphi(i, j)$, then $\Pi_R, \mathcal{T} \models \forall i \neq j.\ \varphi(i, j)$ if and only if $\Pi_R(k), \mathcal{T} \models \bigwedge_{1 \le i, j \le k,\ i \neq j} \varphi(i, j)$ for $1 \le k \le 4$.
4. If the specification is $\forall i \neq j.\ \varphi(i, i+1, j)$, then $\Pi_R, \mathcal{T} \models \forall i \neq j.\ \varphi(i, i+1, j)$ if and only if $\Pi_R(k), \mathcal{T} \models \bigwedge_{1 \le i, j \le k,\ i \neq j} \varphi(i, i+1, j)$ for $1 \le k \le 5$.

In the conjunctions, $i + 1$ is taken modulo $k$, and an empty conjunction is true. Emerson and Namjoshi prove these cutoffs for indexed CTL$^*$ without the next-time operator; Jacobs and Bloem state them for the fragment LTL$\setminus$X used in synthesis. As a consequence, parameterized synthesis for a specification of the first, second, third or fourth form reduces to isomorphic synthesis in rings of size up to $2$, $3$, $4$ or $5$, respectively (Corollary 3.3 of Jacobs and Bloem).

## Depends on

- [Token rings and isomorphic and parameterized realizability](token-rings-and-isomorphic-and-parameterized-rea.md)
- [Formulas of linear temporal logic](../../../Logic/temporal-logic/linear-temporal-logic/formula.md)

## Proof depends on

None.

## Expansion

Jacobs and Bloem cite this theorem without proof. Aminof, Jacobs, Khalimov and Rubin describe the idea of Emerson and Namjoshi's
proof: the system is abstracted by simulating exactly the processes named by the quantified indices, together with the movement
of the token between them, and the only information about that movement that matters is whether the token passes directly from
one named process to another or through processes that are not named. They relate their projection of a system onto the named
processes to the LTS projection of Section 2.1 of Emerson and Namjoshi, and credit the main simulation idea to Theorem 2 there;
their own proof of more general cutoffs also uses a generalization of stuttering trace equivalence. They note that Emerson and
Namjoshi implicitly consider only runs in which the token visits every process infinitely often; the theorem above instead
assumes that the implementation ensures fair token passing. A complete expansion follows the original proof and adds pages for
its steps: the projection of a token ring onto the processes named by a tuple of indices, the simulation theorem of Emerson and
Namjoshi, and the resulting indistinguishability of rings of different sizes by formulas over the named processes, from which
the four cutoffs follow.

## Sources

- S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version arXiv:1401.3588v2: Theorem 3.2 (credited to Emerson and Namjoshi) with the paragraph before it and its footnote on CTL$^*$, Corollary 3.3, and the paragraph "Fairness of Scheduling and Token Passing" of Section 4.2, which states fair token passing as a precondition of Theorem 3.2 and gives the formula above.
- B. Aminof, S. Jacobs, A. Khalimov and S. Rubin, "Parameterized model checking of token-passing systems", *Verification, Model Checking, and Abstract Interpretation (VMCAI 2014)*, Lecture Notes in Computer Science 8318, Springer, 2014, 262–281, doi:[10.1007/978-3-642-54013-4_15](https://doi.org/10.1007/978-3-642-54013-4_15); read in arXiv:1311.4425v3: the introduction ("Previous Results" and the paragraph on the proof techniques of Emerson and Namjoshi and of Clarke et al.), the remark on runs in which the token visits every process infinitely often, and the footnote on the LTS projection.
- E. A. Emerson and K. S. Namjoshi, "On reasoning about rings", *International Journal of Foundations of Computer Science* 14(4), 2003, 527–549, doi:[10.1142/S0129054103001881](https://doi.org/10.1142/S0129054103001881), the original proof (conference version: "Reasoning about rings", POPL 1995, 85–94); not read, cited as in Jacobs and Bloem.
