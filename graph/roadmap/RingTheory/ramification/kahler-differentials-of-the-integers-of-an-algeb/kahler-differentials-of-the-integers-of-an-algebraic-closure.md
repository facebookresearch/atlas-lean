# Kähler differentials of the integers of an algebraic closure

Let $K$ be a finite extension of $\mathbb{Q}_p$ with ring of integers $\mathcal{O}_K$ and residue field $k$, $\bar K$ an
algebraic closure of $K$ with ring of integers $\mathcal{O}_{\bar K}$, $G = \operatorname{Gal}(\bar K/K)$ and $C$ the
completion of $\bar K$, to which the action of $G$ extends by continuity. Let
$\Omega = \Omega_{\mathcal{O}_K}(\mathcal{O}_{\bar K})$ be the $\mathcal{O}_{\bar K}$-module of Kähler differentials of
$\mathcal{O}_{\bar K}$ over $\mathcal{O}_K$, with the semilinear action of $G$. Let $K_0 = \operatorname{Frac} W(k)$, let
$\mathfrak{D}_{K/K_0}$ be the different of $K/K_0$, let $v$ be the valuation of $C$ with $v(p) = 1$, and let

$$\mathfrak{a}_K = \{a \in \bar K \mid v(a) \ge -v(\mathfrak{D}_{K/K_0}) - 1/(p-1)\},$$

with closure $\hat{\mathfrak{a}}_K$ in $C$. Let $T = \varprojlim_n \mu_{p^n}(\bar K)$, the limit along $p$-th powers, and
for a $\mathbb{Z}_p$-module $M$ with an action of $G$ let $M(1) = M \otimes_{\mathbb{Z}_p} T$. Then:

1. The map $\xi \colon \bar K(1) \to \Omega$ that sends $p^{-r} a \otimes (\varepsilon_n)_{n \in \mathbb{N}}$, for
   $r \in \mathbb{N}$ and $a \in \mathcal{O}_{\bar K}$, to $a \, d\varepsilon_r / \varepsilon_r$ is well defined,
   $\mathcal{O}_{\bar K}$-linear and commutes with the action of $G$; it is surjective, and its kernel is
   $\mathfrak{a}_K(1)$.
2. $\xi$ induces isomorphisms $\Omega \simeq (\bar K/\mathfrak{a}_K)(1)$,
   $T_p(\Omega) = \operatorname{Hom}(\mathbb{Q}_p/\mathbb{Z}_p, \Omega) \simeq \hat{\mathfrak{a}}_K(1)$ and
   $V_p(\Omega) = \operatorname{Hom}_{\mathbb{Z}_p}(\mathbb{Q}_p, \Omega) = \mathbb{Q}_p \otimes_{\mathbb{Z}_p} T_p(\Omega) \simeq C(1)$.

This node is still to be broken down.

## Depends on

- [Module of Kähler differentials](../../algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/module-of-kahler-differentials.md),
  for $\Omega$
- [Cyclotomic character and Tate twists](../../../NumberTheory/algebraic-number-theory/galois-representations/cyclotomic-character/exists-cyclotomic-character-tate-twists.md),
  for $T$ and the twists $M(1)$

## Proof depends on

- [Annihilator of the differential of a uniformizer](../different-and-discriminant-ideals/annihilator-of-the-differential-of-a-uniformizer.md),
  for $v(\operatorname{Ann}(db)) = v(\mathfrak{D}_{L/K})$ for a uniformizer $b$ of a finite extension $L$ of $K$
  in $\bar K$ (Fontaine, proof of Lemme 5, p. 386)

## Expansion

A good expansion follows Fontaine's §1.4–1.7 and §2 for the formal multiplicative group, $E = \mathbb{Q}_p$ and
$\pi = p$: Lemme 2 (2.2) and Lemme 3 (2.3), on the differentials of rings of integers of finite extensions;
Lemme 4 (2.4), their injectivity in towers; Lemme 5 (2.5), divisibility in $\Omega$ through annihilators;
Lemme 6 (2.6), the passage from $K_0$ to $K$; Lemme 7 (2.7), the annihilator of $u_r^*(\omega_0)$; Théorème 1
(2.8); and Corollaire 1, by passage to the limit. These steps need pages of their own for the different ideal of an
extension of complete discretely valued fields, which Fontaine takes from Serre, *Corps locaux*, chap. III,
prop. 8, 12, 14 and th. 1 (Lemme 1, 2.1), and for the ramification of the cyclotomic extensions of
$E=\mathbb{Q}_p$: for $E_r=\mathbb{Q}_p(\mu_{p^r})$ with $r\ge1$, $v(\mathfrak{D}_{E_r/E}) = r - 1/(p-1)$, which Fontaine takes from Cassels–Fröhlich, chap. VI, §3,
and Serre, *Corps locaux*, chap. IV, prop. 4 and §3, and chap. XV, §2 (proof of Lemme 7, p. 387).

## Sources

- J.-M. Fontaine, *Formes différentielles et modules de Tate des variétés abéliennes sur les corps locaux*,
  Invent. Math. 65 (1982), 379–409, scan at the Göttinger Digitalisierungszentrum:
  Théorème 1′, 1.7, p. 383, with 0.3,
  pp. 379–380; the map $\xi$, 1.6, p. 382; Théorème 1 and Corollaire 1, pp. 382–383; §2, pp. 384–387 (not read; unverified).
  Fontaine's $K$ is any field of characteristic $0$ complete for a discrete valuation with perfect residue field of
  characteristic $p$ (1.1 and 1.7); this page states the case of a finite extension of $\mathbb{Q}_p$.
