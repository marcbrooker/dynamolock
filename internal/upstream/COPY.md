# Upstream dynamolock, for reproductions

The `.go` files here, except `simhooks.go`, are upstream
cirello.io/dynamolock/v5 at commit `d230087`, copied by

```sh
for f in client.go client_heartbeat.go client_session_monitor.go doc.go errors.go lock.go structs.go; do
  git show d230087:$f > internal/upstream/$f
done
sed -i 's/^package dynamolock$/package upstream/' internal/upstream/*.go
sed -i 's#^package dynamolock // import "cirello.io/dynamolock/v5"$#package upstream#' internal/upstream/doc.go
```

with only the package clause changed. `simhooks.go` adds two methods that
let the tests wait for a Lock's semaphore under `testing/synctest`. The
code is used only by `upstream_test.go`, which reproduces upstream's
problems (docs/spec.md section 7).
