# Holds

For source `[x, y]`, target `[x', y']`, and `≺` equal to `<` in strict mode or `≤` in
weak mode, the endpoint conditions of Bresolin et al. (§2) are:

* `after`: `y = x'` and `x' ≺ y'`.
* `begins`: `x = x'` and `y' ≺ y`.
* `ends`: `x ≺ x'` and `y = y'`.
* `during`: `x ≺ x'` and `y' ≺ y`.
* `later`: `y ≺ x'`.
* `overlaps`: `x ≺ x' ≺ y ≺ y'`.
* `afterBar`: `y' = x` and `x' ≺ y'`.
* `beginsBar`: `x = x'` and `y ≺ y'`.
* `endsBar`: `x' ≺ x` and `y = y'`.
* `duringBar`: `x' ≺ x` and `y ≺ y'`.
* `laterBar`: `y' ≺ x`.
* `overlapsBar`: `x' ≺ x ≺ y' ≺ y`.

The target length is tested in both `after` and `afterBar`, so their strict forms need
not be converses when punctual intervals are allowed.
