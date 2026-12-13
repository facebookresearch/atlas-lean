# Truth of B-FOML formulas in a model

Let $\mathcal{M} = (W, D, \delta, R, \rho)$ be a [model](increasing-domain-models.md) for B-FOML, $w \in W$, and $\sigma : \mathsf{Var} \to D$ a variable assignment; $\sigma[x \mapsto d]$ is the assignment that agrees with $\sigma$ except that it maps $x$ to $d$. Truth $\mathcal{M}, w, \sigma \models \varphi$ of a [formula of B-FOML](bundled-fragment-formulas.md) is defined by induction on $\varphi$:

- $\mathcal{M}, w, \sigma \models P(x_1 \cdots x_n)$ if and only if $(\sigma(x_1), \dots, \sigma(x_n)) \in \rho(P, w)$;
- $\mathcal{M}, w, \sigma \models \neg\varphi$ if and only if $\mathcal{M}, w, \sigma \not\models \varphi$;
- $\mathcal{M}, w, \sigma \models (\varphi \wedge \psi)$ if and only if $\mathcal{M}, w, \sigma \models \varphi$ and $\mathcal{M}, w, \sigma \models \psi$;
- $\mathcal{M}, w, \sigma \models \exists x \Box \varphi$ if and only if there is some $d \in \delta(w)$ such that $\mathcal{M}, v, \sigma[x \mapsto d] \models \varphi$ for all $v$ with $w R v$;
- $\mathcal{M}, w, \sigma \models \forall x \Box \varphi$ if and only if $\mathcal{M}, v, \sigma[x \mapsto d] \models \varphi$ for every $d \in \delta(w)$ and every $v \in W$ with $w R v$.

For the dual bundle $\exists x \Diamond \varphi = \neg \forall x \Box \neg \varphi$ this gives the clause of the source: $\mathcal{M}, w, \sigma \models \exists x \Diamond \varphi$ if and only if there are some $d \in \delta(w)$ and some $v \in W$ such that $w R v$ and $\mathcal{M}, v, \sigma[x \mapsto d] \models \varphi$.

## Remarks

The source writes: "Definition 3. Consider a model $\mathcal{M} = (W, D, \delta, R, \rho)$, $w \in W$. To interpret free variables, we also need a variable assignment $\sigma : \mathsf{Var} \to D$. Given $\mathcal{M} = (W, D, \delta, R, \rho)$, $w \in W$, and an assignment $\sigma$, define $\mathcal{M}, w, \sigma \vDash \varphi$ inductively as follows:" with the clauses "$\mathcal{M}, w, \sigma \vDash P(x_1 \cdots x_n) \Leftrightarrow (\sigma(x_1), \cdots, \sigma(x_n)) \in \rho(P, w)$", "$\mathcal{M}, w, \sigma \vDash \neg\varphi \Leftrightarrow \mathcal{M}, w, \sigma \nvDash \varphi$", "$\mathcal{M}, w, \sigma \vDash (\varphi \wedge \psi) \Leftrightarrow \mathcal{M}, w, \sigma \vDash \varphi$ and $\mathcal{M}, w, \sigma \vDash \psi$", "$\mathcal{M}, w, \sigma \vDash \exists x\Box\varphi \Leftrightarrow$ there is some $d \in \delta(w)$ such that $\mathcal{M}, v, \sigma[x \mapsto d] \vDash \varphi$ for all $v$ s.t. $wRv$" and "$\mathcal{M}, w, \sigma \vDash \exists x\Diamond\varphi \Leftrightarrow$ there is some $d \in \delta(w)$ and some $v \in W$ such that $wRv$ and $\mathcal{M}, v, \sigma[x \mapsto d] \vDash \varphi$", "where $\sigma[x \mapsto d]$ denotes an assignment that is the same as $\sigma$ except for mapping $x$ to $d$." (p. 43:5). The source gives a clause for $\exists x \Diamond$ and none for $\forall x \Box$, of which it is the dual ("$\exists x\Diamond\varphi = \neg\forall x\Box\neg\varphi$ is the dual of $\forall x\Box\varphi$", p. 43:4); the page adds the clause for $\forall x \Box$ under which the source's clause for $\exists x \Diamond$ holds for that abbreviation.

## Depends on

- [Formulas of the bundled fragment B-FOML of first-order modal logic](bundled-fragment-formulas.md)
- [Increasing domain models for B-FOML](increasing-domain-models.md)

## Sources

- A. Padmanabha, R. Ramanujam and Y. Wang, "Bundled fragments of first-order modal logic: (un)decidability", in *38th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2018)*, LIPIcs 122, 43:1–43:20, 2018, doi:[10.4230/LIPIcs.FSTTCS.2018.43](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.43), read in the publisher's open-access copy, whose page numbers are used: Section 2, Definition 1, p. 43:4 (the duals), and Definition 3, p. 43:5.
