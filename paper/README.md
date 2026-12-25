# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation for toeplitz-involution-counts. | Sections 1, 5, 6 | 11 s |
| `paper/figures/make_discovery_architecture.py` | Generate Section 1 Discovery & Proof Architecture schematic (7.14in x 2.60in, 300 DPI). | not named in the text | 20 s |
| `paper/figures/make_hero_graphic.py` | Generate Page-1 wide-banner hero graphic (1:1 print scale, 6.30in x 1.52in, 300 DPI). | not named in the text | 5 s |
| `paper/figures/make_involution_counts.py` | Generate Section 6.1 empirical count plot (7.14in x 2.35in, 300 DPI). | not named in the text | 5 s |
| `paper/figures/make_worked_examples.py` | Generate worked-examples matrix figure (7.14in x 2.26in, 300 DPI). | not named in the text | 5 s |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib.

These files belong to the edition 2026-12-24-v8 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `c0bddabd86d84c29c37bad08b74602d2f170a5ecbff5d1bff95c9d14d615f1bb`; of this copy: `570da4481ff2b60599836cdbf44c9070f14045abd4bc305d9cba1e26ddb8a8fd`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals. SHA-256 of the original: `22afb0747804cc22ee9ec79202aaa94542db4846b18125db3fd0dc8b426c0cbb`; of this copy: `cfb749d7582c9e57318785b17f05a8db3b01f72ffc28a78f3bb4108dfb07960f`.
