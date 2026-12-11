# Prod Ne

Product of the entries of a nonempty list in a semigroup, associated to the
right: `prodNe [a] _ = a` and `prodNe (a :: b :: t) _ = a * prodNe (b :: t) _`.
In a semigroup every association gives the same value, so this is the product
$x_1 x_2 \cdots x_m$ of the source.
