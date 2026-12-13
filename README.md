# Girão–Narayanan: subgraphs of large connectivity and chromatic number (Lean 4)

A Lean 4 / Mathlib formalization of

> António Girão and Bhargav Narayanan, *Subgraphs of large connectivity and chromatic number*,
> Bulletin of the London Mathematical Society **54** (2022), no. 3, 868–875,
> doi:[10.1112/blms.12569](https://doi.org/10.1112/blms.12569), arXiv:[2004.00533](https://arxiv.org/abs/2004.00533) (v2 followed).

in the stronger form used by Delcourt and Postle (*Reducing linear Hadwiger's conjecture to
coloring small graphs*, arXiv:2108.01633, Theorem 5.1): **if `k ≥ 1` and `χ(G) ≥ 7k`, then `G` has a
`k`-connected (induced) subgraph `H` with `χ(H) ≥ χ(G) − 6k`.**

## Compared statements (`GiraoNarayananChallenge.lean`)

All graphs are finite simple graphs `G : SimpleGraph V` with `[Fintype V]`; subgraphs are induced
subgraphs `G.induce (U : Set V)` with `U : Finset V`. Colourability is Mathlib's
`SimpleGraph.Colorable`, chromatic numbers are `SimpleGraph.chromaticNumber : ℕ∞`.

| Lean name | Statement |
|---|---|
| `GiraoNarayanan.girao_narayanan` | For `k ≥ 1` and natural numbers `k, N` with `7k ≤ N + 1`: if `G` is not `N`-colourable, there is `U` such that `G[U]` is `k`-connected and not `(N − 6k)`-colourable. |
| `GiraoNarayanan.girao_narayanan_chromaticNumber` | For `k ≥ 1`: if `7k ≤ χ(G)`, there is `U` such that `G[U]` is `k`-connected and `χ(G) ≤ χ(G[U]) + 6k` (Delcourt–Postle, Theorem 5.1). |
| `GiraoNarayanan.connectivity_and_chromatic` | For `k ≥ 1`: if `7k ≤ χ(G)`, there is `U` such that `G[U]` is `k`-connected and `k ≤ χ(G[U])` (the conclusion of the paper's Theorem 1.1, which assumes `χ(G) ≥ 7k + 1`). |
| `GiraoNarayanan.complete_boundary` | Sanity check: for every `k ≥ 1` the complete graph on `7k` vertices is not `(7k − 1)`-colourable (so the hypotheses of `girao_narayanan` hold at the boundary `N = 7k − 1`), and it has an induced subgraph that is `k`-connected and not `(k − 1)`-colourable. |
| `GiraoNarayanan.isKConnected_top_iff` | Sanity check of the definition: the complete graph on `n` vertices is `k`-connected iff `k < n`. |

**`k`-connectivity** is `Mader.IsKConnected` of the registered entry PALOMAR-2026-10-23-000016
(`jtraverso/mader-connectivity` at `b471abcdfbb303aabc1af26f4531e080729bb469`): a finite graph is
`k`-connected if it has **more than `k` vertices** and stays connected after deleting any set of
fewer than `k` vertices. In particular a single vertex is not `1`-connected. The Challenge
reproduces this definition verbatim (it imports only Mathlib); the Solution imports it from the
dependency, which is required with Lake at the registered commit (not copied).

**Conventions.** `N − 6k` is natural-number subtraction, but under `7k ≤ N + 1` we have
`N ≥ 7k − 1 ≥ 6k`, so it is never truncated; for `k = 1, N = 6` it is `0`, and "not `0`-colourable"
means `U` is nonempty. For an empty vertex type the hypothesis "not `N`-colourable" never holds.
`k = 0` is excluded (`hk : 1 ≤ k`); in `connectivity_and_chromatic` it would fail for the empty
graph. The theorems are about finite graphs only.

## Errata and remarks on the paper

None of them changes a statement of the paper.

* **Typo in Claim 3.1.** The second template is built on `U'' = X ∩ Z`; it must be `X ∪ Z`
  (the gluing along `X` needs `H'' = H[X ∪ Z]`).
* **`χ(G) ≥ 7k` suffices.** The paper fixes a palette of `7k` colours and assumes `χ(G) ≥ 7k + 1`.
  Running the proof with a palette of `N` colours (`N = χ(G) − 1`) works whenever `7k ≤ N + 1`:
  Lemma 2.2 needs `N > 4k`, and Claim 3.2 (greedy cut into at most `q + 2k` groups, each with at
  least `N − 4k` free colours) gives that `G[U]` is not `(N − 6k)`-colourable. This is the form
  stated, without proof, by Delcourt–Postle (Theorem 5.1).
* **Small case of Claim 3.1.** The paper treats separately the case that `H` is a complete graph on
  (at most) `k` vertices; with a palette of `N` colours this case needs `N ≥ 5k`, which holds since
  `N ≥ 7k − 1` (`lt_card_of_witness`: a minimal inextensible set has more than `k` vertices).
* The displayed bound in the proof of Claim 3.2 sums over `v ∈ L_m`; it should read `v ∈ I_m`.

Not formalized: Theorem 1.2 (list colouring) and the discussion of Section 4.

## Layout

* `GiraoNarayananLib/Coloring.lean` — colourings of induced subgraphs as functions `V → ℕ`.
* `GiraoNarayananLib/Templates.lean` — templates, inextensible sets, Lemma 2.1, Lemma 2.2, Claim 3.2,
  the small case of Claim 3.1.
* `GiraoNarayananLib/Glue.lean` — Claim 3.1 (gluing step; a minimal inextensible set stays connected
  after deleting fewer than `k` vertices).
* `GiraoNarayananLib/Main.lean` — `girao_narayanan`.
* `GiraoNarayananLib/Corollaries.lean` — the chromatic-number forms and the sanity checks.
* `GiraoNarayananChallenge.lean`, `GiraoNarayananSolution.lean`, `comparator.json` — Palomar package.
* `checks/*.lean.txt` — axiom and `pp.all` comparison scripts (run with `lake env lean <file>` after
  copying to a `.lean` name), with their outputs in `checks/*.out`.

## Provenance

The library was written in an unpublished development branch (`thm16`, commit `caba49c`,
directory `GiraoNarayanan/`) of the Delcourt–Postle formalization
`jtraverso/delcourt-postle-small-graphs` and imported here with one change: the module paths in the `import` lines
(`GiraoNarayanan.*` → `GiraoNarayananLib.*`); no declaration was changed. `Corollaries.lean`, the
Challenge/Solution pair and the checks are new in this repository. The Delcourt–Postle package is
meant to **require this entry** instead of keeping its own copy of these files.

## Build

Lean `v4.35.0-rc3`, Mathlib `v4.35.0-rc3` (`c55e6e786f49471c72fbddbec5415808896aec1e`), and
`jtraverso/mader-connectivity` at `b471abcdfbb303aabc1af26f4531e080729bb469`:

```
lake exe cache get
lake build
```

Axioms of every compared theorem: `propext`, `Classical.choice`, `Quot.sound`.

## License

Apache-2.0 (see `LICENSE`). Lean code: Juan Pablo Traverso Gianini, with AI assistance (see
`formalization.yaml`).
