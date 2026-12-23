# Choosing how to display the coherences

The [current diagrams](../design/diagrams.md) combine a static
explanation with an interactive viewer. These choices came from
comparing the rendered versions in December 2026.

## Alternatives and tradeoffs

- Embedded LaTeX rendered in the site. SVG gave continuous arrows,
  dashed diagonals and predictable label placement in both diagrams.
  The source images remain readable without the site stylesheet.
- An inline viewer put controls and formulas alongside the proofs.
  A dedicated page gives the solid and inspector room to share the
  viewport. The static preview remains a link on GitHub.
- The two views share the same vertices and directed edges. Switching
  directly between them makes corresponding faces easy to compare.
  A slider would require explaining the intermediate shapes.
- Coloring both halves of a flat hexagon suggested the face colors of
  the solid. Removing the fill left the routes and shared diagonal
  distinct. The [static overview][svg] reserves color for the two
  intermediate sections.
- Some element names are local arguments or expressions. Linking them
  to a whole segment made that segment look like their definition.
  The inspector shows the expressions as text. The overview links to
  declarations, including the type `Permutahedron`. Its lowercase
  pattern describes how to unpack a value.

A two-column diagram followed opposite vertices down the prisms.
It made the difference between moving `w` and reversing all four
letters explicit, but took up much of the inspector. The
[worked example](../../Bonak/Truncations/Coherence/Permutahedron.lagda.md#reversing-four-restrictions)
now sits beside the static figure. The viewer links directly to it.

[svg]: ../../docs/figures/permutahedron.svg
