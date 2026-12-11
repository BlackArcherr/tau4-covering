#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

toolchain=$(lean --print-prefix)
docker build -t tau4-checker - <<'DOCKER'
FROM ubuntu:24.04
RUN apt-get update && apt-get install -y --no-install-recommends git
ENV PATH="/opt/lean/bin:${PATH}" HOME=/tmp
WORKDIR /work
DOCKER

for group in proofs paper supplement; do
  "scripts/export-$group.sh"
  file="$PWD/.lake/build/tau4-$group.ndjson"
  sha256sum "$file"
  # This runner uses an outer container for isolation. Only the toolchain
  # and the export being checked are visible from the host, both read-only.
  docker run --rm --network none --read-only --tmpfs /tmp --cap-drop ALL \
    --security-opt no-new-privileges --user "$(id -u):$(id -g)" \
    --mount "type=bind,source=$toolchain,target=/opt/lean,readonly" \
    --mount "type=bind,source=$file,target=/work/proof.ndjson,readonly" \
    --env RAYON_NUM_THREADS=2 --env LEAN_NUM_THREADS=2 \
    tau4-checker lake check --paranoid --inadvisably-no-sandbox --from-export=/work/proof.ndjson
done
