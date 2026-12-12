# Density of sites outside the simulation squares

In the red–black Robinson simulation structure, consider a macro-tile of order $2n+1$. The number of its sites outside the red squares up to simulation scale $n$ is $O(12^n)$ as $n\to\infty$. The periodic grid $G_n$ of sites left outside those squares has density $\rho_n=O((3/4)^n)$.

## Proof idea

In counting the covered sites at the next scale, Gayral and Sablik distinguish the new central red square from the twelve surrounding macro-tiles of the previous simulation scale. A macro-tile of order $2n+1$ has $\Theta(16^n)$ sites in all.

## Depends on

- [Finite tile rules for the two blank-input simulations](robinson-blank-input-simulations.md)

## Proof depends on

None.

## Sources

- L. Gayral and M. Sablik, [“Arithmetical Hierarchy of the Besicovitch-Stability of Noisy Tilings”](https://doi.org/10.1007/s00224-023-10142-y), *Theory of Computing Systems* 67 (2023), 1209–1240, Lemma 5.4 and the density estimate immediately following it.
