# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation script for generalized-quadrangle-c8-lift. | Sections 5, 8 | 3 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
They need Python 3 and no other package.

These files belong to the edition 2026-12-13-v8 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `inputs/lean/receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `b9655dd2c323eb909f6494e208988fcedbcdfe9e18ee48f32120d7bb9911bc99`; of this copy: `86a918c3336763c6d6482136f121abb8bb662d48f3f9930868120866f316deca`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `c1c9841e9d0e7f0b57f53974d33117bc3fbed760689eb28ac9a887a0be64c203`; of this copy: `4a95323f37c98ed5c1f40a98a06fcb8fb9b592c9d797f9cd65ac85b753a1c70a`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `a5b2f4371118ea92e5e42049d13cd5f58998c376bac4b9c4796453593c5bef2c`; of this copy: `86a918c3336763c6d6482136f121abb8bb662d48f3f9930868120866f316deca`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals. SHA-256 of the original: `c901ba1d3a471affc1e92f26764e17d184ba43e98dbfa3d46b10f4c7072c01be`; of this copy: `0ecc77f35f29ea796914a8ea7e4c6d337ce563852a82a93e7ad296e0e5aec2f9`.
