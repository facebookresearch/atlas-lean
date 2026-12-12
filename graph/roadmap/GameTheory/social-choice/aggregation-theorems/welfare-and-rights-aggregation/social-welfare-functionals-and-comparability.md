# Social Welfare Functionals and Comparability

Throughout, $N=\{1,\dots,n\}$ is a finite set of individuals with $n\ge 2$, and $X$ is a set of social alternatives with $\lvert X\rvert\ge 3$. An *ordering* of $X$ is a complete and transitive binary relation on $X$; write $\mathcal{R}(X)$ for the set of orderings of $X$. For a binary relation $R$, its strict part $P$ is given by $x\,P\,y$ iff $x\,R\,y$ and not $y\,R\,x$, and its symmetric part $I$ by $x\,I\,y$ iff $x\,R\,y$ and $y\,R\,x$.

## Definition

**Preference profiles and social decision functions.** A preference profile is a tuple $R=(R_1,\dots,R_n)\in\mathcal{R}(X)^N$. A *social decision function* on a domain $\mathcal{D}\subseteq\mathcal{R}(X)^N$ assigns to each profile $R\in\mathcal{D}$ a reflexive and complete binary relation $R^f$ on $X$ whose strict part $P^f$ is acyclic: there is no finite sequence $x_1,\dots,x_k$ of alternatives with $x_1\,P^f\,x_2$, $x_2\,P^f\,x_3$, $\dots$, $x_{k-1}\,P^f\,x_k$ and $x_k\,P^f\,x_1$. Acyclicity guarantees that every finite nonempty set of alternatives has a maximal element for $R^f$.

- *Unrestricted domain*: $\mathcal{D}=\mathcal{R}(X)^N$.
- *Weak Pareto principle*: if $x\,P_i\,y$ for every $i\in N$, then $x\,P^f\,y$.
- An individual $i$ is *decisive over* a pair $\{x,y\}$ of distinct alternatives if, for every profile in the domain, $x\,P_i\,y$ implies $x\,P^f\,y$ and $y\,P_i\,x$ implies $y\,P^f\,x$.
- *Minimal liberalism*: there are distinct individuals $j,k$ and pairs $\{x,y\}$ and $\{z,w\}$ of distinct alternatives such that $j$ is decisive over $\{x,y\}$ and $k$ is decisive over $\{z,w\}$.

**Utility profiles and social welfare functionals.** A utility profile is a function $u\colon X\to\mathbb{R}^N$, written $u(x)=(u_1(x),\dots,u_n(x))$; let $\mathcal{U}$ be the set of all utility profiles. A *social welfare functional* on a domain $\mathcal{D}\subseteq\mathcal{U}$ is a map $F\colon\mathcal{D}\to\mathcal{R}(X)$; write $R_u=F(u)$, with strict part $P_u$ and symmetric part $I_u$. The standard conditions are:

- *Unrestricted domain*: $\mathcal{D}=\mathcal{U}$.
- *Independence of irrelevant alternatives*: if $u(x)=u'(x)$ and $u(y)=u'(y)$, then $x\,R_u\,y$ iff $x\,R_{u'}\,y$.
- *Pareto indifference*: if $u(x)=u(y)$, then $x\,I_u\,y$.
- *Weak Pareto*: if $u_i(x)>u_i(y)$ for every $i\in N$, then $x\,P_u\,y$.
- *Strong Pareto*: if $u_i(x)\ge u_i(y)$ for every $i\in N$, then $x\,R_u\,y$; if moreover $u_j(x)>u_j(y)$ for some $j$, then $x\,P_u\,y$.
- *Anonymity*: for every permutation $\sigma$ of $N$, the profile $u^\sigma$ defined by $u^\sigma_i=u_{\sigma(i)}$ satisfies $R_{u^\sigma}=R_u$.
- *Continuity*: for every $u\in\mathcal{U}$ and distinct $x,y\in X$, the sets $\{v\in\mathbb{R}^N : x\,R_{u[x\mapsto v]}\,y\}$ and $\{v\in\mathbb{R}^N : y\,R_{u[x\mapsto v]}\,x\}$ are closed in $\mathbb{R}^N$, where $u[x\mapsto v]$ agrees with $u$ except that its value at $x$ is $v$.
- *Hammond equity*: if $j\ne k$, $u_i(x)=u_i(y)$ for all $i\notin\{j,k\}$, and $u_k(y)<u_k(x)<u_j(x)<u_j(y)$, then $x\,R_u\,y$.

**Measurability and comparability.** Let $\Phi$ be a set of $n$-tuples $\varphi=(\varphi_1,\dots,\varphi_n)$ of strictly increasing functions $\mathbb{R}\to\mathbb{R}$, acting on utility profiles by $(\varphi\circ u)_i=\varphi_i\circ u_i$. A social welfare functional is *$\Phi$-invariant* if $R_{\varphi\circ u}=R_u$ for every $u$ in its domain and every $\varphi\in\Phi$. The standard invariance classes are:

- *Ordinal non-comparability* (ONC): each $\varphi_i$ is an arbitrary strictly increasing function.
- *Cardinal non-comparability* (CNC): $\varphi_i(t)=a_i+b_i t$ with $a_i\in\mathbb{R}$ and $b_i>0$.
- *Ordinal level comparability* (OLC): $\varphi_1=\dots=\varphi_n$ is an arbitrary strictly increasing function.
- *Cardinal unit comparability* (CUC): $\varphi_i(t)=a_i+b t$ with $a_i\in\mathbb{R}$ and a common $b>0$.
- *Cardinal full comparability* (CFC): $\varphi_i(t)=a+b t$ with a common $a\in\mathbb{R}$ and a common $b>0$.

Under unrestricted domain, ONC invariance and independence of irrelevant alternatives, for countable $X$, a social welfare functional carries exactly the information of an Arrovian social welfare function defined on preference profiles.

**Utilitarian and leximin rules.** A social welfare functional is *utilitarian* if $x\,R_u\,y$ iff $\sum_{i\in N}u_i(x)\ge\sum_{i\in N}u_i(y)$. For $v\in\mathbb{R}^N$ let $v_{(1)}\le\dots\le v_{(n)}$ be its components listed in nondecreasing order. A social welfare functional is *leximin* if $x\,P_u\,y$ exactly when there is $k$ with $u(x)_{(i)}=u(y)_{(i)}$ for all $i<k$ and $u(x)_{(k)}>u(y)_{(k)}$, and $x\,I_u\,y$ exactly when $u(x)_{(i)}=u(y)_{(i)}$ for all $i$.

## Depends on

None beyond binary relations, orderings and real-valued functions.

## Sources

- Amartya Sen, "The Impossibility of a Paretian Liberal", *Journal of Political Economy* 78(1):152–157, 1970, [doi:10.1086/259614](https://doi.org/10.1086/259614).
- Claude d'Aspremont and Louis Gevers, "Equity and the Informational Basis of Collective Choice", *The Review of Economic Studies* 44(2):199–209, 1977, [doi:10.2307/2297061](https://doi.org/10.2307/2297061).
- Kevin W. S. Roberts, "Interpersonal Comparability and Social Choice Theory", *The Review of Economic Studies* 47(2):421–439, 1980, [doi:10.2307/2297002](https://doi.org/10.2307/2297002).
