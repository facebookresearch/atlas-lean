# Simple-minded output is characterized by the rules SI, AND and WO

Input/output logic treats a code of conditional norms as a black box: a set of conditions goes in, and the obligations it triggers come out.

**Definitions.** Let $L$ be a classical propositional language, and for $X\subseteq L$ let $\mathrm{Cn}(X)$ be the set of formulas made true by every valuation that makes all members of $X$ true (with $\bot$ false); write $b\vdash a$ for $a\in\mathrm{Cn}(\{b\})$. A *generating set* is a set $G\subseteq L\times L$ of pairs $(a,x)$, read as conditional norms with body $a$ and head $x$. For $X\subseteq L$ put $G(X)=\{x : (a,x)\in G \text{ for some } a\in X\}$. The *simple-minded output* of an input $A\subseteq L$ is

$$
\mathrm{out}_1(G,A)=\mathrm{Cn}\bigl(G(\mathrm{Cn}(A))\bigr).
$$

A pair $(a,x)$ is *derivable* from $G$, written $(a,x)\in\mathrm{deriv}_1(G)$ or $x\in\mathrm{deriv}_1(G,a)$, if it lies in the least set of pairs that contains $G$ and the pair $(t,t)$ for a tautology $t$ and is closed under

- SI: from $(a,x)$ infer $(b,x)$ whenever $b\vdash a$;
- AND: from $(a,x)$ and $(a,y)$ infer $(a,x\wedge y)$;
- WO: from $(a,x)$ infer $(a,y)$ whenever $x\vdash y$.

For a set $A$, $x\in\mathrm{deriv}_1(G,A)$ means $x\in\mathrm{deriv}_1(G,a)$ for some conjunction $a$ of finitely many elements of $A$, the empty conjunction being a tautology.

**Theorem.** For every generating set $G$ and input $A$: $\mathrm{out}_1(G,A)=\mathrm{deriv}_1(G,A)$.

## Sources

- D. Makinson and L. van der Torre, "Input/output logics", *Journal of Philosophical Logic* 29(4) (2000), 383–408, doi:[10.1023/A:1004748624537](https://doi.org/10.1023/A:1004748624537); authors' copy on the second author's institutional site: [source text](https://icr.uni.lu/leonvandertorre/papers/jpl00.pdf), §2 (generating sets, out(G,A)), §3.1 (definition of simple-minded output $\mathrm{out}_1(G,A)=\mathrm{Cn}(G(\mathrm{Cn}(A)))$), §3.2 (derivability from G with the pair (t,t); rules SI, AND, WO; derivability for sets of inputs; Observation 1).
