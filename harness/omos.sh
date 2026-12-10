#!/bin/sh
# omos.sh OP [JSON] — Open Math OS Platform API call (wiki 898); the key never reaches argv or output.
KEY_FILE=${OPENMATHOS_KEY_FILE:-$HOME/work/math/.openmath-api-key}
op=$1; body=${2:-'{}'}
printf 'Authorization: Bearer %s\n' "$(tr -d '\n\r ' < "$KEY_FILE")" |
  curl -s -m 120 -H @- -H 'content-type: application/json' "https://os.openmathmodel.org/v1/$op" -d "$body"
