# Horn Filler

For `G : SimplicialObject GrpCat.{u}`, `n : ℕ`, missing index `i : Fin (n + 3)`, and face
family `h : Fin (n + 3) → (underlying G) _⦋n + 1⦌`, the `(n + 2)`-simplex `hornFiller G i h`
is `upperPass G i h i`. It is obtained by the increasing lower-face pass followed by the
decreasing upper-face pass. The definition accepts any family `h`; when the prescribed faces are
compatible away from `i` (`FaceCompatible G i h`), `hornFiller_face` shows that it has each of
those faces.
