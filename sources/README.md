# Replaying comparisons

Each count is the number of initially black cells. The [source notes](../SOURCES.md) explain the mathematical role and license of the boards. The verifier checks pinned SHA-256 values before reading the files.

From the repository root run

```sh
python3 sources/baselines.py
```

For the 231-cell example, pass an unmodified copy of [Ellwood's coordinates](https://github.com/hggy6frdch-hue/langton-ant-231/blob/df0b2d8eb89ae5e6c942a29d45ee706481e33e2a/cells_231.json). This optional input is not redistributed here.

```sh
mkdir -p local
curl -fL https://raw.githubusercontent.com/hggy6frdch-hue/langton-ant-231/df0b2d8eb89ae5e6c942a29d45ee706481e33e2a/cells_231.json -o local/cells_231.json
python3 sources/baselines.py --ellwood local/cells_231.json
```

| Initial cells | Steps before comparison | Reference lap | Differences | Closure |
|---:|---:|---:|---:|---:|
| 741 | 0 | 0 | 0 | 0 |
| 487 | 18,487 | 0 | 1,079 | 1,502 |
| 385 | 17,542 | 0 | 916 | 1,417 |
| 233 | 26,458 | 3 | 1,308 | 1,650 |
| 231 | 21,310 | 0 | 1,278 | 1,999 |

The Morihara files are exact copies of [the 385-cell example](https://github.com/chw5gvkd82-cpu/langtons-ant-spiral-seeds/blob/47ff1c515c4c5efb339c5fdc35b2dc7b91e722b5/ancestors/s7-42x52-385-17542.json) and [the 487-cell example](https://github.com/chw5gvkd82-cpu/langtons-ant-spiral-seeds/blob/47ff1c515c4c5efb339c5fdc35b2dc7b91e722b5/ancestors/s9-42x46-487-18487.json), renamed here. See [Morihara's MIT notice](LICENSE-Morihara.txt). Muller's certificate in this table uses the lap-3 comparison established for this project. The other examples hit the initial reference pose. A successful closure has zero intersection with the first-lap footprint. When comparing two such counts, keep in mind which reference time was used.
